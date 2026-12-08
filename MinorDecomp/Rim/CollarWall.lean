module

public import MinorDecomp.Rim.Clearing
public import MinorDecomp.Planar.Main
import MinorDecomp.Plane.NonAlternating
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Claim 9.E: High treewidth in a suffix quotient supplies a square-grid pocket

This file formalizes Section 9, Subsection "Why high treewidth supplies a square" of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

Given `RimHypotheses J Ω d b`, a vertex-induced residual `F = (rimAugGraph J Ω)[V_F]` containing
a permitted pair `(C, E_C, W, E_H)`, and a connected (or empty) suffix `U ⊆ V_F`, if the suffix
quotient `Q = suffixQuotient F U` admits **no** square-grid hit (`SquareGridHit (rimParam d b) Q
(rimAugGraph J Ω).n x`), then `Q` admits a tree decomposition of width at most
`planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)`.
-/

namespace MinorDecomp

private lemma cw_mem_support_append {α : Type*} {G : SimpleGraph α} {a b c : α}
    (p : G.Walk a b) (q : G.Walk b c) {x : α} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

private lemma cw_lab_sv {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b :=
  hM.lab_eq_of_sameVertex h

private def cwRestrictLab (M : NodeMap) (P : ℕ → Prop) [DecidablePred P] : NodeMap where
  toMap := M.toMap
  lab z := match M.lab z with
    | some v => if P v then some v else none
    | none => none

private lemma cwRestrictLab_isValid {M : NodeMap} (hM : M.IsValid)
    (P : ℕ → Prop) [DecidablePred P] : (cwRestrictLab M P).IsValid := by
  refine ⟨hM.1, fun x => ⟨?_, ?_⟩, fun x y v hx hy => ?_⟩
  · dsimp only [cwRestrictLab]; rw [(hM.2.1 x).1]
  · dsimp only [cwRestrictLab]; rw [(hM.2.1 x).2]
  · dsimp only [cwRestrictLab] at hx hy
    cases h1 : M.lab x with
    | none => rw [h1] at hx; cases hx
    | some a =>
      rw [h1] at hx; dsimp only at hx; split_ifs at hx with hPa
      cases h2 : M.lab y with
      | none => rw [h2] at hy; cases hy
      | some b =>
        rw [h2] at hy; dsimp only at hy; split_ifs at hy with hPb
        have ha : a = v := Option.some.inj hx
        have hb : b = v := Option.some.inj hy
        exact hM.2.2 x y v (ha ▸ h1) (hb ▸ h2)

private lemma cwRestrictLab_eq_some_iff {M : NodeMap} (P : ℕ → Prop) [DecidablePred P]
    {z : Fin M.F} {v : ℕ} :
    (cwRestrictLab M P).lab z = some v ↔ M.lab z = some v ∧ P v := by
  dsimp only [cwRestrictLab]
  cases h : M.lab z with
  | none => simp
  | some a =>
    by_cases hP : P a
    · simp only [hP, ↓reduceIte, Option.some.injEq]
      exact ⟨fun hEq => ⟨hEq, hEq ▸ hP⟩, fun ⟨hEq, _⟩ => hEq⟩
    · simp only [hP, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hEq hPv; exact hP (Option.some.inj hEq ▸ hPv)

/-! ## Part 1: Lifting rooted grids from `Q = F / U` back to `F` -/

/-- No `p × p` grid minor model in `Q = suffixQuotient F U` is rooted in `W' = W.image mapQ`
when `U` is empty or connected in `F` (Section 9). -/
private theorem quotient_no_rooted_grid {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b)
    {V_F U : Finset ℕ}
    (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (hU : U ⊆ V_F)
    (hU_conn : U = ∅ ∨ (residualGraph (rimAugGraph J Ω) V_F).IsConnectedSet (U : Set ℕ))
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H) :
    let F := residualGraph (rimAugGraph J Ω) V_F
    let Q := suffixQuotient F U
    let mapQ : ℕ → ℕ := fun v => if v ∈ U then F.n else v
    ¬ ∃ M_p : MinorModel,
      M_p.IsModel (grid (rimParam d b) (rimParam d b)) Q ∧
      M_p.IsRootedIn (grid (rimParam d b) (rimParam d b)) ((W.image mapQ : Finset ℕ) : Set ℕ) := by
  classical
  intro F Q mapQ
  rintro ⟨M_p, hMp, hMp_root⟩
  let p := rimParam d b
  have hp4 : 4 ≤ p := by unfold p rimParam; omega
  have hU_rng : U ⊆ Finset.range F.n := fun u hu => hVF (hU hu)
  -- Helper: every vertex in any branch of `M_p` has a `Q`-neighbor (since every vertex of `grid p p` has degree ≥ 2).
  have hhas_Q_nbr : ∀ z < p * p, ∀ v ∈ M_p.branchSet z, ∃ w, Q.adj.Adj v w := by
    intro z hz v hv
    have hMp_adj : ∀ {g₁ g₂ : ℕ}, (grid p p).adj.Adj g₁ g₂ →
        ∃ a ∈ M_p.branchSet g₁, ∃ b ∈ M_p.branchSet g₂, Q.adj.Adj a b := by
      intro g₁ g₂ hadj
      obtain ⟨hne, e, he, hJ⟩ := hadj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hMp.2.2.2.2.2 ⟨k, hk⟩
      have hlt := grid_isValid p p _ (List.getElem_mem hk)
      change a ∈ M_p.branchSet ((grid p p).edges[k]'hk).1 at ha
      change b ∈ M_p.branchSet ((grid p p).edges[k]'hk).2 at hb
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at ha; rw [h2] at hb
        have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
          (hMp.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
        exact ⟨a, ha, b, hb, ⟨hab, Q.edge ⟨M_p.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
      · rw [h1] at ha; rw [h2] at hb
        have hba : b ≠ a := fun hEq => Set.disjoint_left.mp
          (hMp.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
        exact ⟨b, hb, a, ha, ⟨hba, Q.edge ⟨M_p.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
    -- Every `z < p * p` has a neighbor `z'` in `grid p p`.
    have hz_nbr : ∃ z', (grid p p).adj.Adj z z' := by
      let r := z / p; let col := z % p
      have hr : r < p := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr hz
      have hcol : col < p := Nat.mod_lt z (by omega)
      have hz_eq : z = gridVertex p r col := by
        unfold gridVertex r col; rw [Nat.mul_comm (z / p) p, Nat.div_add_mod]
      rw [hz_eq]
      by_cases hc : col + 1 < p
      · exact ⟨gridVertex p r (col + 1), grid_adj_horiz hr hc⟩
      · have hpos : 0 < col := by omega
        exact ⟨gridVertex p r (col - 1), (by rw [show col = (col - 1) + 1 by omega]; exact (grid_adj_horiz hr (by omega)).symm)⟩
    obtain ⟨z', hzz'⟩ := hz_nbr
    obtain ⟨a, ha, b, hb, habQ⟩ := hMp_adj hzz'
    by_cases hva : v = a
    · exact ⟨b, hva ▸ habQ⟩
    · obtain ⟨q⟩ := (hMp.2.2.2.1 z hz).preconnected ⟨v, hv⟩ ⟨a, ha⟩
      cases q with
      | nil => exact absurd rfl hva
      | cons hstep _ => exact ⟨_, hstep⟩
  -- Therefore no branch of `M_p` contains any `u ∈ U`, and if `U = ∅` no branch contains `F.n`.
  have hno_U : ∀ z < p * p, ∀ v ∈ M_p.branchSet z, v ∉ U := by
    intro z hz v hv hvU
    obtain ⟨w, hvw⟩ := hhas_Q_nbr z hz v hv
    exact suffixQuotient_not_adj_of_mem_U hU_rng hvU hvw
  have hno_y_of_empty : U = ∅ → ∀ z < p * p, F.n ∉ M_p.branchSet z := by
    intro hUe z hz hy
    obtain ⟨w, hyw⟩ := hhas_Q_nbr z hz F.n hy
    rw [suffixQuotient_adj_iff] at hyw
    rcases hyw with ⟨h1, _, _, _, _⟩ | ⟨h1, _, _, _, _⟩ | ⟨_, _, _, u, hu, _⟩
    · omega
    · omega
    · rw [hUe] at hu; exact absurd hu (Finset.notMem_empty u)
  -- Expand `y = F.n` to `U` in each branch of `M_p`!
  let brF : List (List ℕ) := List.ofFn fun z : Fin (p * p) =>
    if F.n ∈ M_p.branchSet z.1 then
      ((M_p.branch.getD z.1 []).filter (· ≠ F.n)) ++ U.toList
    else M_p.branch.getD z.1 []
  have hbrF_mem : ∀ z (hz : z < p * p) (v : ℕ),
      v ∈ brF.getD z [] ↔
        (v ∈ M_p.branchSet z ∧ v ≠ F.n) ∨ (F.n ∈ M_p.branchSet z ∧ v ∈ U) := by
    intro z hz v
    rw [List.getD_eq_getElem _ _ (by simp [brF, hz])]
    simp only [brF, List.getElem_ofFn]
    split_ifs with hy
    · simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ne_eq, Finset.mem_toList,
        MinorModel.branchSet, Set.mem_ofPred_eq]
      have hy' : F.n ∈ M_p.branch.getD z [] := hy
      simp only [hy', true_and]
    · simp only [MinorModel.branchSet, Set.mem_ofPred_eq]
      constructor
      · intro hv; exact Or.inl ⟨hv, fun h => hy (h ▸ hv)⟩
      · rintro (⟨hv, _⟩ | ⟨hF, _⟩)
        · exact hv
        · exact absurd hF hy
  have hMp_lt : ∀ z < p * p, ∀ v ∈ M_p.branchSet z, v < F.n + 1 := fun z hz v hv =>
    hMp.2.2.1 z hz v hv
  -- Every `Q`-edge between `M_p.branchSet z₁` and `M_p.branchSet z₂` lifts to an `F`-edge between `brF z₁` and `brF z₂`!
  have hlift_edge : ∀ z₁ < p * p, ∀ z₂ < p * p, ∀ a ∈ M_p.branchSet z₁, ∀ b ∈ M_p.branchSet z₂,
      Q.adj.Adj a b → ∃ a' ∈ brF.getD z₁ [], ∃ b' ∈ brF.getD z₂ [], F.adj.Adj a' b' := by
    intro z₁ hz₁ z₂ hz₂ a ha b hb habQ
    rw [suffixQuotient_adj_iff] at habQ
    rcases habQ with ⟨ha_lt, hb_lt, _, _, habF⟩ | ⟨ha_lt, _, rfl, u, huU, hauF⟩ | ⟨hb_lt, _, rfl, u, huU, hbuF⟩
    · exact ⟨a, (hbrF_mem z₁ hz₁ a).mpr (Or.inl ⟨ha, by omega⟩),
             b, (hbrF_mem z₂ hz₂ b).mpr (Or.inl ⟨hb, by omega⟩), habF⟩
    · exact ⟨a, (hbrF_mem z₁ hz₁ a).mpr (Or.inl ⟨ha, by omega⟩),
             u, (hbrF_mem z₂ hz₂ u).mpr (Or.inr ⟨hb, huU⟩), hauF⟩
    · exact ⟨u, (hbrF_mem z₁ hz₁ u).mpr (Or.inr ⟨ha, huU⟩),
             b, (hbrF_mem z₂ hz₂ b).mpr (Or.inl ⟨hb, by omega⟩), hbuF.symm⟩
  have hedge_ex : ∀ j : Fin (grid p p).m,
      ∃ idx : Fin F.m,
        ∃ a ∈ brF.getD ((grid p p).edge j).1 [],
          ∃ b ∈ brF.getD ((grid p p).edge j).2 [],
            Joins (F.edge idx) a b := by
    intro j
    obtain ⟨hgm, a, ha, b, hb, hJ⟩ := hMp.2.2.2.2.2 j
    have hlt := grid_isValid p p _ (List.getElem_mem j.2)
    have hne_g := (grid_isSimple p p).2.1 _ (List.getElem_mem j.2)
    have hab_ne : a ≠ b := fun hEq => Set.disjoint_left.mp
      (hMp.2.2.2.2.1 _ hlt.1 _ hlt.2 hne_g) ha (hEq ▸ hb)
    obtain ⟨a', ha', b', hb', habF⟩ := hlift_edge _ hlt.1 _ hlt.2 a ha b hb ⟨hab_ne, _, List.getElem_mem hgm, hJ⟩
    obtain ⟨_, e, he, hJ'⟩ := habF
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨idx, hidx⟩, a', ha', b', hb', hJ'⟩
  let M_F : MinorModel :=
    { branch := brF
      edge := List.ofFn fun j : Fin (grid p p).m => (hedge_ex j).choose.1 }
  have hMF_br : ∀ z < p * p, ∀ v, v ∈ M_F.branchSet z ↔
      (v ∈ M_p.branchSet z ∧ v ≠ F.n) ∨ (F.n ∈ M_p.branchSet z ∧ v ∈ U) :=
    fun z hz v => hbrF_mem z hz v
  have hMF_model : M_F.IsModel (grid p p) F := by
    refine ⟨by simp [M_F, brF, grid], by simp [M_F], ?_, ?_, ?_, ?_⟩
    · intro z hz v hv
      rcases (hMF_br z hz v).mp hv with ⟨hvQ, hvne⟩ | ⟨_, hvU⟩
      · have := hMp_lt z hz v hvQ; omega
      · exact Finset.mem_range.mp (hU_rng hvU)
    · intro z hz
      by_cases hy : F.n ∈ M_p.branchSet z
      · have hU_conn' : F.IsConnectedSet (U : Set ℕ) :=
          hU_conn.resolve_left fun hUe => hno_y_of_empty hUe z hz hy
        obtain ⟨⟨u₀, hu₀⟩⟩ := hU_conn'.nonempty
        refine { nonempty := ⟨⟨u₀, (hMF_br z hz u₀).mpr (Or.inr ⟨hy, hu₀⟩)⟩⟩, preconnected := fun a b => ?_ }
        -- Every vertex in `M_F.branchSet z` reaches `u₀` in `F[M_F.branchSet z]`.
        have hU_reach : ∀ u (hu : u ∈ U),
            (F.adj.induce (M_F.branchSet z)).Reachable
              ⟨u, (hMF_br z hz u).mpr (Or.inr ⟨hy, hu⟩)⟩
              ⟨u₀, (hMF_br z hz u₀).mpr (Or.inr ⟨hy, hu₀⟩)⟩ := by
          intro u hu
          obtain ⟨q⟩ := hU_conn'.preconnected ⟨u, hu⟩ ⟨u₀, hu₀⟩
          let hom : (F.adj.induce (U : Set ℕ)) →g (F.adj.induce (M_F.branchSet z)) :=
            { toFun := fun t => ⟨t.1, (hMF_br z hz t.1).mpr (Or.inr ⟨hy, t.2⟩)⟩
              map_rel' := fun h => h }
          exact ⟨q.map hom⟩
        have hto_u0 : ∀ t : {v // v ∈ M_F.branchSet z},
            (F.adj.induce (M_F.branchSet z)).Reachable t ⟨u₀, (hMF_br z hz u₀).mpr (Or.inr ⟨hy, hu₀⟩)⟩ := by
          intro t
          rcases (hMF_br z hz t.1).mp t.2 with ⟨htQ, htne⟩ | ⟨_, htU⟩
          · obtain ⟨q⟩ := (hMp.2.2.2.1 z hz).preconnected ⟨t.1, htQ⟩ ⟨F.n, hy⟩
            -- Induct on `q` from `t.1` to `F.n` inside `M_p.branchSet z`!
            have hwalk_to_U : ∀ {s e : {v // v ∈ M_p.branchSet z}}
                (w : (Q.adj.induce (M_p.branchSet z)).Walk s e) (hsne : s.1 ≠ F.n), e.1 = F.n →
                (F.adj.induce (M_F.branchSet z)).Reachable
                  ⟨s.1, (hMF_br z hz s.1).mpr (Or.inl ⟨s.2, hsne⟩)⟩
                  ⟨u₀, (hMF_br z hz u₀).mpr (Or.inr ⟨hy, hu₀⟩)⟩ := by
              intro s e w; induction w with
              | @nil s => intro hsne hs; exact absurd hs hsne
              | @cons s s₁ e hss1 rest ih =>
                intro hsne he
                have hss1Q : Q.adj.Adj s.1 s₁.1 := hss1
                rw [suffixQuotient_adj_iff] at hss1Q
                rcases hss1Q with ⟨_, hs1_lt, _, _, hss1F⟩ | ⟨_, _, hs1y, u, huU, hsuF⟩ | ⟨_, _, hsy, _, _, _⟩
                · have hs1ne : s₁.1 ≠ F.n := by omega
                  have hstep : (F.adj.induce (M_F.branchSet z)).Adj
                      ⟨s.1, (hMF_br z hz s.1).mpr (Or.inl ⟨s.2, hsne⟩)⟩
                      ⟨s₁.1, (hMF_br z hz s₁.1).mpr (Or.inl ⟨s₁.2, hs1ne⟩)⟩ := hss1F
                  exact hstep.reachable.trans (ih hs1ne he)
                · have hstep : (F.adj.induce (M_F.branchSet z)).Adj
                      ⟨s.1, (hMF_br z hz s.1).mpr (Or.inl ⟨s.2, hsne⟩)⟩
                      ⟨u, (hMF_br z hz u).mpr (Or.inr ⟨hy, huU⟩)⟩ := hsuF
                  exact hstep.reachable.trans (hU_reach u huU)
                · exact absurd hsy hsne
            exact hwalk_to_U q htne rfl
          · exact hU_reach t.1 htU
        exact (hto_u0 a).trans (hto_u0 b).symm
      · -- `F.n ∉ M_p.branchSet z`: branch is unchanged, every `Q`-edge is an `F`-edge!
        obtain ⟨⟨v₀, hv₀⟩⟩ := (hMp.2.2.2.1 z hz).nonempty
        have hv₀ne : v₀ ≠ F.n := fun h => hy (h ▸ hv₀)
        refine { nonempty := ⟨⟨v₀, (hMF_br z hz v₀).mpr (Or.inl ⟨hv₀, hv₀ne⟩)⟩⟩, preconnected := fun a b => ?_ }
        have haQ : a.1 ∈ M_p.branchSet z := ((hMF_br z hz a.1).mp a.2).elim (·.1) (fun h => absurd h.1 hy)
        have hbQ : b.1 ∈ M_p.branchSet z := ((hMF_br z hz b.1).mp b.2).elim (·.1) (fun h => absurd h.1 hy)
        obtain ⟨q⟩ := (hMp.2.2.2.1 z hz).preconnected ⟨a.1, haQ⟩ ⟨b.1, hbQ⟩
        let hom : (Q.adj.induce (M_p.branchSet z)) →g (F.adj.induce (M_F.branchSet z)) :=
          { toFun := fun t => ⟨t.1, (hMF_br z hz t.1).mpr (Or.inl ⟨t.2, fun h => hy (h ▸ t.2)⟩)⟩
            map_rel' := fun {r t} hrt => by
              have hrtQ : Q.adj.Adj r.1 t.1 := hrt
              rw [suffixQuotient_adj_iff] at hrtQ
              rcases hrtQ with ⟨_, _, _, _, hF⟩ | ⟨_, _, hty, _, _, _⟩ | ⟨_, _, hry, _, _, _⟩
              · exact hF
              · exact absurd (hty ▸ t.2) hy
              · exact absurd (hry ▸ r.2) hy }
        exact ⟨q.map hom⟩
    · intro z₁ hz₁ z₂ hz₂ hne
      rw [Set.disjoint_left]
      intro v hv1 hv2
      rcases (hMF_br z₁ hz₁ v).mp hv1 with ⟨h1, _⟩ | ⟨hy1, hvU⟩
      · rcases (hMF_br z₂ hz₂ v).mp hv2 with ⟨h2, _⟩ | ⟨_, hvU⟩
        · exact Set.disjoint_left.mp (hMp.2.2.2.2.1 z₁ hz₁ z₂ hz₂ hne) h1 h2
        · exact hno_U z₁ hz₁ v h1 hvU
      · rcases (hMF_br z₂ hz₂ v).mp hv2 with ⟨h2, _⟩ | ⟨hy2, _⟩
        · exact hno_U z₂ hz₂ v h2 hvU
        · exact Set.disjoint_left.mp (hMp.2.2.2.2.1 z₁ hz₁ z₂ hz₂ hne) hy1 hy2
    · intro j
      have hget : M_F.edge.getD j.1 0 = (hedge_ex j).choose.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [M_F])]; simp [M_F]
      refine ⟨by rw [hget]; exact (hedge_ex j).choose.2, ?_⟩
      obtain ⟨a, ha, b, hb, hJ⟩ := (hedge_ex j).choose_spec
      have hfin : (⟨M_F.edge.getD j.1 0, by rw [hget]; exact (hedge_ex j).choose.2⟩ : Fin F.m) = (hedge_ex j).choose :=
        Fin.ext hget
      exact ⟨a, ha, b, hb, by rw [hfin]; exact hJ⟩
  have hMF_root : M_F.IsRootedIn (grid p p) (W : Set ℕ) := by
    intro z hz
    obtain ⟨w', hw'_br, hw'W⟩ := hMp_root z hz
    obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hw'W
    by_cases hwU : w ∈ U
    · have hy : F.n ∈ M_p.branchSet z := by simpa [mapQ, hwU] using hw'_br
      exact ⟨w, (hMF_br z hz w).mpr (Or.inr ⟨hy, hwU⟩), hwW⟩
    · have hw_br : w ∈ M_p.branchSet z := by simpa [mapQ, hwU] using hw'_br
      have hw_ne : w ≠ F.n := by
        have hlt := Finset.mem_range.mp (hVF (hP.2.2.1 hwW))
        have hFn : F.n = (rimAugGraph J Ω).n := rfl
        omega
      exact ⟨w, (hMF_br z hz w).mpr (Or.inl ⟨hw_br, hw_ne⟩), hwW⟩
  exact lemma_9_2_no_rooted_grid hH hP hMF_model hMF_root

/-! ## Part 2: Plane `NodeMap` for `Q / W'` -/

/-- Sphere `NodeMap` realizing `Q / W'` with `W' = W.image mapQ` contracted to `w_id = F.n + 1`
(Section 9). -/
private theorem quotient_contract_W_sphere_nodeMap {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b)
    {V_F U : Finset ℕ}
    (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (hU : U ⊆ V_F)
    (hU_conn : U = ∅ ∨ (residualGraph (rimAugGraph J Ω) V_F).IsConnectedSet (U : Set ℕ))
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H) :
    let F := residualGraph (rimAugGraph J Ω) V_F
    let Q := suffixQuotient F U
    let mapQ : ℕ → ℕ := fun v => if v ∈ U then F.n else v
    let W' : Finset ℕ := W.image mapQ
    let w_id : ℕ := F.n + 1
    let φW : ℕ → ℕ := fun v => if v ∈ W' then w_id else v
    ∃ NM : NodeMap,
      NM.IsValid ∧ NM.eulerChar = 2 ∧
      (∀ u v, Q.adj.Adj u v → φW u ≠ φW v →
        ∃ z : Fin NM.F, NM.lab z = some (φW u) ∧ NM.lab (NM.t0 z) = some (φW v)) := by
  classical
  intro F Q mapQ W' w_id φW
  let F₀ := rimAugGraph J Ω
  let F_ext := exteriorWithHub J Ω V_F C W E_H
  obtain ⟨hCyc, hC_lt, hW_sub, hW_lt, hC_sub, hW_offΩ, hEH_ends, _, hOffC_EH, _, _, hExtPlan⟩ := hP
  have hFext_val : F_ext.IsValid := exteriorWithHub_isValid hH.1 hC_lt W E_H
  have hF_n : F.n = J.n + 1 := rfl
  have hF_n' : F.n = (rimAugGraph J Ω).n := rfl
  have hfr_eq : freshHub J = F.n := rfl
  -- Key property: no `F`-edge joins `W \ C` to outside `W`!
  have hF_no_WoffC_out : ∀ u ∈ W, u ∉ C → ∀ v, F.adj.Adj u v → v ∈ W := by
    intro u huW huC v huv
    obtain ⟨_, _, hne, e, he, hJ⟩ := residualGraph_adj_iff.mp huv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have hu_ltJ : u < J.n := hW_lt u huW
    have hu_notΩ : u ∉ Ω := hW_offΩ u huW huC
    have hidx_J : idx < J.m := by
      by_contra hge
      push Not at hge
      have hm := rimAugGraph_m J Ω
      have hidx_m : idx < (rimAugGraph J Ω).m := hidx
      by_cases hfl : idx < J.m + Ω.length
      · have hEq : F₀.edge ⟨idx, hidx⟩ = (Ω[idx - J.m]'(by omega), Ω[(idx - J.m + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
          have hfin : (⟨idx, hidx⟩ : Fin F₀.m) = ⟨J.m + (idx - J.m), by rw [show F₀.m = (rimAugGraph J Ω).m from rfl, hm]; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact rimAugGraph_edge_flagged (by omega)
        change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ; rw [hEq] at hJ
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu_notΩ (h1 ▸ List.getElem_mem _)
        · exact hu_notΩ (h2 ▸ List.getElem_mem _)
      · have hEq : F₀.edge ⟨idx, hidx⟩ = (J.n, Ω[idx - (J.m + Ω.length)]'(by omega)) := by
          have hfin : (⟨idx, hidx⟩ : Fin F₀.m) = ⟨J.m + Ω.length + (idx - (J.m + Ω.length)), by rw [show F₀.m = (rimAugGraph J Ω).m from rfl, hm]; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]; exact rimAugGraph_edge_hub (by omega)
        change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ; rw [hEq] at hJ
        rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact hu_notΩ (h2 ▸ List.getElem_mem _)
    have hEq : F₀.edge ⟨idx, hidx⟩ = J.edge ⟨idx, hidx_J⟩ := rimAugGraph_edge_orig hidx_J
    change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ; rw [hEq] at hJ
    have hidx_EH : idx ∈ E_H := by
      apply hOffC_EH ⟨idx, hidx_J⟩
      rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨h1 ▸ huW, h1 ▸ huC⟩
      · exact Or.inr ⟨h2 ▸ huW, h2 ▸ huC⟩
    obtain ⟨hjm, h1W, h2W⟩ := hEH_ends idx hidx_EH
    rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ h2W
    · exact h1 ▸ h1W
  -- Helper: every `F`-edge `(u, v)` with `u, v ∈ V_F \ (W \ C)` and `(u ∉ W ∨ v ∉ W)` is an edge of `F_ext`!
  have hF_to_Fext : ∀ u v, F.adj.Adj u v → (u ∉ W ∨ v ∉ W) → F_ext.adj.Adj u v := by
    intro u v huv hout
    obtain ⟨huVF, hvVF, hne, e, he, hJ⟩ := residualGraph_adj_iff.mp huv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    change Joins (F₀.edge ⟨idx, hidx⟩) u v at hJ
    have hu_ext : u ∈ V_F \ (W \ C.toFinset) := Finset.mem_sdiff.mpr ⟨huVF, fun h => by
      obtain ⟨huW, huC⟩ := Finset.mem_sdiff.mp h
      have hvW := hF_no_WoffC_out u huW (fun hc => huC (List.mem_toFinset.mpr hc)) v huv
      rcases hout with h1 | h2; exact h1 huW; exact h2 hvW⟩
    have hv_ext : v ∈ V_F \ (W \ C.toFinset) := Finset.mem_sdiff.mpr ⟨hvVF, fun h => by
      obtain ⟨hvW, hvC⟩ := Finset.mem_sdiff.mp h
      have huW := hF_no_WoffC_out v hvW (fun hc => hvC (List.mem_toFinset.mpr hc)) u huv.symm
      rcases hout with h1 | h2; exact h1 huW; exact h2 hvW⟩
    have hnotEH : idx ∉ E_H := by
      intro hEH
      obtain ⟨hjm, h1W, h2W⟩ := hEH_ends idx hEH
      have hEq : F₀.edge ⟨idx, hidx⟩ = J.edge ⟨idx, hjm⟩ := rimAugGraph_edge_orig hjm
      rw [hEq] at hJ
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hout with h' | h'; exact h' (h1 ▸ h1W); exact h' (h2 ▸ h2W)
      · rcases hout with h' | h'; exact h' (h2 ▸ h2W); exact h' (h1 ▸ h1W)
    have h1e : (F₀.edge ⟨idx, hidx⟩).1 ∈ V_F \ (W \ C.toFinset) := by
      rcases hJ with ⟨h1, _⟩ | ⟨h1, _⟩; exact h1 ▸ hu_ext; exact h1 ▸ hv_ext
    have h2e : (F₀.edge ⟨idx, hidx⟩).2 ∈ V_F \ (W \ C.toFinset) := by
      rcases hJ with ⟨_, h2⟩ | ⟨_, h2⟩; exact h2 ▸ hv_ext; exact h2 ▸ hu_ext
    refine ⟨hne, F₀.edge ⟨idx, hidx⟩, List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨⟨idx, hidx⟩, List.mem_finRange _, ?_⟩), hJ⟩
    have hcond : idx ∉ E_H ∧ (F₀.edge ⟨idx, hidx⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
        (F₀.edge ⟨idx, hidx⟩).2 ∈ V_F \ (W \ C.toFinset) := ⟨hnotEH, h1e, h2e⟩
    change (if idx ∉ E_H ∧ (F₀.edge ⟨idx, hidx⟩).1 ∈ V_F \ (W \ C.toFinset) ∧
      (F₀.edge ⟨idx, hidx⟩).2 ∈ V_F \ (W \ C.toFinset) then some (F₀.edge ⟨idx, hidx⟩) else none) =
      some (F₀.edge ⟨idx, hidx⟩)
    split_ifs; rfl
  -- Step 1: Contract `C_star = insert (freshHub J) C.toFinset` in `F_ext` to `freshHub J = F.n`,
  -- then restrict to `≤ F.n` and relabel `F.n ↦ w_id = F.n + 1` to obtain `NM_1` realizing `F / W`!
  obtain ⟨NM_0, hNM0, hχ0, _, hadj0⟩ := (embedsIn_sphere_iff_adj_nodeMap hFext_val).mp hExtPlan
  let C_star : Finset ℕ := insert (freshHub J) C.toFinset
  have hCstar_conn : F_ext.IsConnectedSet (C_star : Set ℕ) := by
    refine { nonempty := ⟨⟨freshHub J, Finset.mem_insert_self _ _⟩⟩, preconnected := fun a b => ?_ }
    have hto : ∀ t : {v // v ∈ (C_star : Set ℕ)},
        (F_ext.adj.induce (C_star : Set ℕ)).Reachable ⟨freshHub J, Finset.mem_insert_self _ _⟩ t := by
      intro t
      rcases Finset.mem_insert.mp t.2 with ht | htC
      · have hEq : t = ⟨freshHub J, Finset.mem_insert_self _ _⟩ := Subtype.ext ht
        rw [hEq]
      · have hc : t.1 ∈ C := List.mem_toFinset.mp htC
        have hne : freshHub J ≠ t.1 := by have := hC_lt t.1 hc; unfold freshHub; omega
        have hadj : F_ext.adj.Adj (freshHub J) t.1 :=
          ⟨hne, (freshHub J, t.1), List.mem_append_right _ (List.mem_map.mpr ⟨t.1, hc, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
        exact SimpleGraph.Adj.reachable hadj
    exact (hto a).symm.trans (hto b)
  obtain ⟨NM_1a, hNM1a, hχ1, _, hadj1a⟩ :=
    NM_0.contract_connectedSet hNM0 hχ0 hadj0 (Finset.mem_insert_self (freshHub J) C.toFinset) hCstar_conn
  let rel1 : ℕ → ℕ := fun v => if v = freshHub J then w_id else if v = w_id then freshHub J else v
  have hwid_fr : w_id = freshHub J + 1 := rfl
  have hrel1_inj : Function.Injective rel1 := by
    have hinv : ∀ v, rel1 (rel1 v) = v := fun v => by
      dsimp only [rel1]; split_ifs <;> omega
    intro a b hEq; rw [← hinv a, ← hinv b, hEq]
  let NM_1 : NodeMap := NM_1a.relabel rel1
  have hNM1 : NM_1.IsValid := NodeMap.relabel_isValid hNM1a hrel1_inj
  -- `NM_1` realizes every `F`-edge `(u, v)` with `φF u ≠ φF v` (where `φF v = if v ∈ W then w_id else v`)!
  let φF : ℕ → ℕ := fun v => if v ∈ W then w_id else v
  have hNM1_F : ∀ u v, F.adj.Adj u v → φF u ≠ φF v →
      ∃ z : Fin NM_1.F, NM_1.lab z = some (φF u) ∧ NM_1.lab (NM_1.t0 z) = some (φF v) := by
    intro u v huv hne_φ
    have hout : u ∉ W ∨ v ∉ W := by
      by_contra hall; push Not at hall; apply hne_φ; simp [φF, hall.1, hall.2]
    obtain ⟨z0, hz0u, hz0v⟩ := hadj0 u v (hF_to_Fext u v huv hout)
    have hmem_of_W : ∀ a b, a ∈ W → b ∉ W → F.adj.Adj a b → a ∈ C_star := fun a b haW hbW hab => by
      by_contra hnot
      have haC : a ∉ C := fun hc => hnot (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hc))
      exact hbW (hF_no_WoffC_out a haW haC b hab)
    let φFa : ℕ → ℕ := fun t => if t ∈ W then freshHub J else t
    have hrel_eq : ∀ t, t ∈ V_F → rel1 (φFa t) = φF t := by
      intro t htVF
      have ht_lt : t < freshHub J := by have := Finset.mem_range.mp (hVF htVF); rw [← hF_n', ← hfr_eq] at this; exact this
      by_cases htW : t ∈ W
      · simp [φFa, φF, rel1, htW]
      · dsimp only [φFa, φF, rel1]; split_ifs <;> omega
    have hu_VF := (residualGraph_adj_iff.mp huv).1
    have hv_VF := (residualGraph_adj_iff.mp huv).2.1
    have hu_ok : φFa u ∉ C_star ∨ φFa u = freshHub J := by
      by_cases huW : u ∈ W
      · exact Or.inr (by simp [φFa, huW])
      · left; simp only [φFa, huW, ↓reduceIte, C_star, Finset.mem_insert, List.mem_toFinset, not_or]
        have hu_lt := Finset.mem_range.mp (hVF hu_VF)
        exact ⟨by rw [← hF_n', ← hfr_eq] at hu_lt; omega, fun hC => huW (hC_sub (List.mem_toFinset.mpr hC))⟩
    have hv_ok : φFa v ∉ C_star ∨ φFa v = freshHub J := by
      by_cases hvW : v ∈ W
      · exact Or.inr (by simp [φFa, hvW])
      · left; simp only [φFa, hvW, ↓reduceIte, C_star, Finset.mem_insert, List.mem_toFinset, not_or]
        have hv_lt := Finset.mem_range.mp (hVF hv_VF)
        exact ⟨by rw [← hF_n', ← hfr_eq] at hv_lt; omega, fun hC => hvW (hC_sub (List.mem_toFinset.mpr hC))⟩
    have hne_a : φFa u ≠ φFa v := fun hEq => hne_φ (by rw [← hrel_eq u hu_VF, ← hrel_eq v hv_VF, hEq])
    obtain ⟨z1, hz1u, hz1v⟩ := hadj1a (φFa u) (φFa v) hne_a hu_ok hv_ok ⟨z0,
      by by_cases huW : u ∈ W
         · exact Or.inr ⟨by simp [φFa, huW], u, hmem_of_W u v huW (hout.resolve_left (not_not.mpr huW)) huv, hz0u⟩
         · exact Or.inl (by simp [φFa, huW, hz0u]),
      by by_cases hvW : v ∈ W
         · exact Or.inr ⟨by simp [φFa, hvW], v, hmem_of_W v u hvW (hout.resolve_right (not_not.mpr hvW)) huv.symm, hz0v⟩
         · exact Or.inl (by simp [φFa, hvW, hz0v])⟩
    refine ⟨z1, ?_, ?_⟩
    · change Option.map rel1 (NM_1a.lab z1) = some (φF u); rw [hz1u]; simp [hrel_eq u hu_VF]
    · change Option.map rel1 (NM_1a.lab (NM_1a.t0 z1)) = some (φF v); rw [hz1v]; simp [hrel_eq v hv_VF]
  -- Step 2: Now contract `U`'s image in `NM_1` (3 cases: `U = ∅`, `Disjoint U W`, or `(U ∩ W).Nonempty`).
  rcases hU_conn with rfl | hU_c
  · -- Case 1: `U = ∅`. Then `W' = W`, and every `Q`-edge is an `F`-edge!
    refine ⟨NM_1, hNM1, hχ1, fun u v huv hne_φ => ?_⟩
    rw [suffixQuotient_adj_iff] at huv
    rcases huv with ⟨_, _, _, _, huvF⟩ | ⟨_, _, _, w, hw, _⟩ | ⟨_, _, _, w, hw, _⟩
    · have hW'_eq : W' = W := by
        ext t; simp only [W', Finset.mem_image, mapQ, Finset.notMem_empty, ↓reduceIte, exists_eq_right]
      have hφ_eq : ∀ t, φW t = φF t := fun t => by simp only [φW, φF, hW'_eq]
      rw [hφ_eq u, hφ_eq v] at hne_φ ⊢
      exact hNM1_F u v huvF hne_φ
    · exact absurd hw (Finset.notMem_empty w)
    · exact absurd hw (Finset.notMem_empty w)
  · by_cases hdisj_UW : Disjoint U W
    · -- Case 2: `U` is connected in `F` and disjoint from `W`!
      -- Contract `U` to `u₀ ∈ U` in `NM_1`, restrict labels to `(V_F \ (W ∪ U)) ∪ {u₀, w_id}`, then swap `u₀ ↔ F.n`!
      obtain ⟨⟨u₀, hu₀U⟩⟩ := hU_c.nonempty
      have hU_adj1 : ∀ a b, (residualGraph F U).adj.Adj a b →
          ∃ z : Fin NM_1.F, NM_1.lab z = some a ∧ NM_1.lab (NM_1.t0 z) = some b := by
        intro a b hab
        obtain ⟨haU, hbU, habF⟩ := residualGraph_adj_iff.mp hab
        have haW : a ∉ W := Finset.disjoint_left.mp hdisj_UW haU
        have hbW : b ∉ W := Finset.disjoint_left.mp hdisj_UW hbU
        have h1 : φF a = a := by simp [φF, haW]
        have h2 : φF b = b := by simp [φF, hbW]
        simpa [h1, h2] using hNM1_F a b habF (by rw [h1, h2]; exact F.adj.ne_of_adj habF)
      have hU_conn_res : (residualGraph F U).IsConnectedSet (U : Set ℕ) := by
        refine { nonempty := hU_c.nonempty, preconnected := fun a b => ?_ }
        obtain ⟨q⟩ := hU_c.preconnected a b
        let hom : (F.adj.induce (U : Set ℕ)) →g ((residualGraph F U).adj.induce (U : Set ℕ)) :=
          { toFun := id, map_rel' := fun {r t} hrt => residualGraph_adj_iff.mpr ⟨r.2, t.2, hrt⟩ }
        exact ⟨q.map hom⟩
      obtain ⟨NM_2, hNM2, hχ2, _, hadj2⟩ :=
        NM_1.contract_connectedSet hNM1 hχ1 hU_adj1 hu₀U hU_conn_res
      let swapU (v : ℕ) : ℕ := if v = u₀ then F.n else if v = F.n then u₀ else v
      have hswapU_inj : Function.Injective swapU := fun a b hEq => by
        dsimp [swapU] at hEq; split_ifs at hEq <;> omega
      let P_keep : ℕ → Prop := fun v => (v ∈ V_F ∧ v ∉ U) ∨ v = u₀ ∨ v = w_id
      let NM_3 := (cwRestrictLab NM_2 P_keep).relabel swapU
      have hNM3 : NM_3.IsValid := NodeMap.relabel_isValid (cwRestrictLab_isValid hNM2 P_keep) hswapU_inj
      have hW'_eq : W' = W := by
        ext t; simp only [W', Finset.mem_image, mapQ]
        constructor
        · rintro ⟨w, hwW, rfl⟩
          have hwU : w ∉ U := Finset.disjoint_right.mp hdisj_UW hwW
          simpa [hwU] using hwW
        · intro htW
          have htU : t ∉ U := Finset.disjoint_right.mp hdisj_UW htW
          exact ⟨t, htW, by simp [htU]⟩
      have hu₀_lt : u₀ < F.n := Finset.mem_range.mp (hVF (hU hu₀U))
      have hFn_notW' : F.n ∉ W' := by rw [hW'_eq]; intro h; have := Finset.mem_range.mp (hVF (hW_sub h)); rw [← hF_n'] at this; omega
      have hφW_eq : ∀ t, t ∉ U → t < F.n → φW t = φF t := fun t _ _ => by simp only [φW, φF, hW'_eq]
      have hφW_Fn : φW F.n = F.n := by simp [φW, hFn_notW']
      have hwid_notU : w_id ∉ U := fun h => by
        have hlt := Finset.mem_range.mp (hVF (hU h))
        rw [← hF_n'] at hlt; dsimp only [w_id] at hlt; omega
      refine ⟨NM_3, hNM3, hχ2, fun u v huv hne_φ => ?_⟩
      -- Helper to lift an `NM_2` edge `(a, b)` into `NM_3`!
      have hto3 : ∀ a b, P_keep a → P_keep b →
          (∃ z : Fin NM_2.F, NM_2.lab z = some a ∧ NM_2.lab (NM_2.t0 z) = some b) →
          ∃ z : Fin NM_3.F, NM_3.lab z = some (swapU a) ∧ NM_3.lab (NM_3.t0 z) = some (swapU b) := by
        rintro a b haP hbP ⟨z, hza, hzb⟩
        refine ⟨z, ?_, ?_⟩
        · change Option.map swapU ((cwRestrictLab NM_2 P_keep).lab z) = some (swapU a)
          rw [(cwRestrictLab_eq_some_iff P_keep).mpr ⟨hza, haP⟩]; rfl
        · change Option.map swapU ((cwRestrictLab NM_2 P_keep).lab (NM_2.t0 z)) = some (swapU b)
          rw [(cwRestrictLab_eq_some_iff P_keep).mpr ⟨hzb, hbP⟩]; rfl
      have hP_of_φF : ∀ t, t ∈ V_F → t ∉ U → P_keep (φF t) ∧ swapU (φF t) = φW t ∧ (φF t ∉ U ∨ φF t = u₀) := by
        intro t htVF htU
        have ht_lt : t < F.n := Finset.mem_range.mp (hVF htVF)
        by_cases htW : t ∈ W
        · have h1 : φF t = w_id := by simp [φF, htW]
          have h2 : φW t = w_id := by rw [hφW_eq t htU ht_lt]; exact h1
          refine ⟨by rw [h1]; exact Or.inr (Or.inr rfl), ?_, Or.inl (by rw [h1]; exact hwid_notU)⟩
          rw [h1, h2]; dsimp [swapU, w_id]; split_ifs <;> omega
        · have h1 : φF t = t := by simp [φF, htW]
          have h2 : φW t = t := by rw [hφW_eq t htU ht_lt]; exact h1
          refine ⟨by rw [h1]; exact Or.inl ⟨htVF, htU⟩, ?_, Or.inl (by rw [h1]; exact htU)⟩
          rw [h1, h2]; dsimp [swapU]
          have ht_ne_u0 : t ≠ u₀ := fun h => htU (h ▸ hu₀U)
          split_ifs <;> omega
      rw [suffixQuotient_adj_iff] at huv
      rcases huv with ⟨hu_lt, hv_lt, huU, hvU, huvF⟩ | ⟨hu_lt, huU, rfl, w, hwU, huwF⟩ | ⟨hv_lt, hvU, rfl, w, hwU, hvwF⟩
      · have huVF : u ∈ V_F := (residualGraph_adj_iff.mp huvF).1
        have hvVF : v ∈ V_F := (residualGraph_adj_iff.mp huvF).2.1
        obtain ⟨huP, huSw, hu_ok⟩ := hP_of_φF u huVF huU
        obtain ⟨hvP, hvSw, hv_ok⟩ := hP_of_φF v hvVF hvU
        have hne_φF : φF u ≠ φF v := by rwa [← hφW_eq u huU hu_lt, ← hφW_eq v hvU hv_lt]
        obtain ⟨z1, hz1u, hz1v⟩ := hNM1_F u v huvF hne_φF
        rw [← huSw, ← hvSw]
        exact hto3 _ _ huP hvP (hadj2 _ _ hne_φF hu_ok hv_ok ⟨z1, Or.inl hz1u, Or.inl hz1v⟩)
      · have huVF : u ∈ V_F := (residualGraph_adj_iff.mp huwF).1
        obtain ⟨huP, huSw, hu_ok⟩ := hP_of_φF u huVF huU
        have hwW : w ∉ W := Finset.disjoint_left.mp hdisj_UW hwU
        have hφFw : φF w = w := by simp [φF, hwW]
        have hne_φF : φF u ≠ w := fun hEq => by
          rcases hu_ok with h1 | h2
          · exact h1 (hEq.symm ▸ hwU)
          · by_cases huW : u ∈ W
            · have : φF u = w_id := by simp [φF, huW]
              rw [this] at h2; dsimp [w_id] at h2; omega
            · have : φF u = u := by simp [φF, huW]
              rw [this] at h2; exact huU (h2 ▸ hu₀U)
        obtain ⟨z1, hz1u, hz1w⟩ := hNM1_F u w huwF (by rw [hφFw]; exact hne_φF)
        rw [hφFw] at hz1w
        have hne_u0 : φF u ≠ u₀ := fun h => by
          rcases hu_ok with h1 | _
          · exact h1 (h ▸ hu₀U)
          · by_cases huW : u ∈ W
            · have : φF u = w_id := by simp [φF, huW]
              rw [this] at h; dsimp [w_id] at h; omega
            · have : φF u = u := by simp [φF, huW]
              rw [this] at h; exact huU (h ▸ hu₀U)
        have hsw_u0 : swapU u₀ = φW F.n := by rw [hφW_Fn]; simp [swapU]
        rw [← huSw, ← hsw_u0]
        exact hto3 _ _ huP (Or.inr (Or.inl rfl))
          (hadj2 _ _ hne_u0 hu_ok (Or.inr rfl) ⟨z1, Or.inl hz1u, Or.inr ⟨rfl, w, hwU, hz1w⟩⟩)
      · have hvVF : v ∈ V_F := (residualGraph_adj_iff.mp hvwF).1
        obtain ⟨hvP, hvSw, hv_ok⟩ := hP_of_φF v hvVF hvU
        have hwW : w ∉ W := Finset.disjoint_left.mp hdisj_UW hwU
        have hφFw : φF w = w := by simp [φF, hwW]
        have hne_φF : w ≠ φF v := fun hEq => by
          rcases hv_ok with h1 | h2
          · exact h1 (hEq ▸ hwU)
          · by_cases hvW : v ∈ W
            · have : φF v = w_id := by simp [φF, hvW]
              rw [this] at h2; dsimp [w_id] at h2; omega
            · have : φF v = v := by simp [φF, hvW]
              rw [this] at h2; exact hvU (h2 ▸ hu₀U)
        obtain ⟨z1, hz1w, hz1v⟩ := hNM1_F w v hvwF.symm (by rw [hφFw]; exact hne_φF)
        rw [hφFw] at hz1w
        have hne_u0 : u₀ ≠ φF v := fun h => by
          rcases hv_ok with h1 | _
          · exact h1 (h.symm ▸ hu₀U)
          · by_cases hvW : v ∈ W
            · have : φF v = w_id := by simp [φF, hvW]
              rw [this] at h; dsimp [w_id] at h; omega
            · have : φF v = v := by simp [φF, hvW]
              rw [this] at h; exact hvU (h.symm ▸ hu₀U)
        have hsw_u0 : swapU u₀ = φW F.n := by rw [hφW_Fn]; simp [swapU]
        rw [← hsw_u0, ← hvSw]
        exact hto3 _ _ (Or.inr (Or.inl rfl)) hvP
          (hadj2 _ _ hne_u0 (Or.inr rfl) hv_ok ⟨z1, Or.inr ⟨rfl, w, hwU, hz1w⟩, Or.inl hz1v⟩)
    · -- Case 3: `U` is connected in `F` and meets `W` (`∃ w₀ ∈ U, w₀ ∈ W`)!
      -- Then `y = F.n ∈ W'`, and `U' = insert w_id (U \ W)` is connected in `F / W` (`NM_1`), so contract `U'` to `w_id`!
      rw [Finset.not_disjoint_iff] at hdisj_UW
      obtain ⟨w₀, hw₀U, hw₀W⟩ := hdisj_UW
      have hFn_W' : F.n ∈ W' := Finset.mem_image.mpr ⟨w₀, hw₀W, by simp [mapQ, hw₀U]⟩
      let U' : Finset ℕ := insert w_id (U \ W)
      -- Build a small graph `G_U'` on `U'` whose edges are realized in `NM_1`, and show `U'` is connected in `G_U'`!
      let G_U' : Graph :=
        { n := F.n + 2
          edges := (U'.toList).flatMap fun a => (U'.toList).filterMap fun b =>
            if a ≠ b ∧ ∃ z : Fin NM_1.F, NM_1.lab z = some a ∧ NM_1.lab (NM_1.t0 z) = some b
            then some (a, b) else none }
      have hGU'_adj : ∀ a b, G_U'.adj.Adj a b →
          ∃ z : Fin NM_1.F, NM_1.lab z = some a ∧ NM_1.lab (NM_1.t0 z) = some b := by
        rintro a b ⟨_, e, he, hJ⟩
        simp only [G_U', List.mem_flatMap, List.mem_filterMap, Finset.mem_toList] at he
        obtain ⟨x, _, y, _, hxy⟩ := he
        split_ifs at hxy with hc
        simp only [Option.some.injEq] at hxy; subst hxy
        obtain ⟨z, hzx, hzy⟩ := hc.2
        rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨z, hzx, hzy⟩
        · exact ⟨NM_1.t0 z, hzy, by rw [hNM1.1.t0_t0]; exact hzx⟩
      have hGU'_conn : G_U'.IsConnectedSet (U' : Set ℕ) := by
        refine { nonempty := ⟨⟨w_id, Finset.mem_insert_self _ _⟩⟩, preconnected := fun a b => ?_ }
        have hto : ∀ t : {v // v ∈ (U' : Set ℕ)},
            (G_U'.adj.induce (U' : Set ℕ)).Reachable t ⟨w_id, Finset.mem_insert_self _ _⟩ := by
          intro t
          rcases Finset.mem_insert.mp t.2 with ht | htUW
          · have hEq : t = ⟨w_id, Finset.mem_insert_self _ _⟩ := Subtype.ext ht
            rw [hEq]
          · obtain ⟨htU, htW⟩ := Finset.mem_sdiff.mp htUW
            obtain ⟨q⟩ := hU_c.preconnected ⟨t.1, htU⟩ ⟨w₀, hw₀U⟩
            have hwalk : ∀ {s e : {v // v ∈ (U : Set ℕ)}}
                (w : (F.adj.induce (U : Set ℕ)).Walk s e) (hsW : s.1 ∉ W), e.1 ∈ W →
                (G_U'.adj.induce (U' : Set ℕ)).Reachable
                  ⟨s.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s.2, hsW⟩)⟩
                  ⟨w_id, Finset.mem_insert_self _ _⟩ := by
              intro s e w; induction w with
              | @nil s => intro hsW hs; exact absurd hs hsW
              | @cons s s₁ e hss1 rest ih =>
                intro hsW heW
                have hφs : φF s.1 = s.1 := by simp [φF, hsW]
                by_cases hs1W : s₁.1 ∈ W
                · have hφs1 : φF s₁.1 = w_id := by simp [φF, hs1W]
                  have hne_s : s.1 ≠ w_id := by have := Finset.mem_range.mp (hVF (hU s.2)); rw [← hF_n'] at this; dsimp [w_id]; omega
                  obtain ⟨z, hzs, hzw⟩ := hNM1_F s.1 s₁.1 hss1 (by rw [hφs, hφs1]; exact hne_s)
                  rw [hφs] at hzs; rw [hφs1] at hzw
                  have hadj : G_U'.adj.Adj s.1 w_id := ⟨hne_s, (s.1, w_id), by
                    simp only [G_U', List.mem_flatMap, List.mem_filterMap, Finset.mem_toList]
                    refine ⟨s.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s.2, hsW⟩),
                      w_id, Finset.mem_insert_self _ _, ?_⟩
                    split_ifs with hc
                    · rfl
                    · exact absurd ⟨hne_s, z, hzs, hzw⟩ hc, Or.inl ⟨rfl, rfl⟩⟩
                  exact SimpleGraph.Adj.reachable (show (G_U'.adj.induce (U' : Set ℕ)).Adj _ _ from hadj)
                · have hφs1 : φF s₁.1 = s₁.1 := by simp [φF, hs1W]
                  have hne_s : s.1 ≠ s₁.1 := F.adj.ne_of_adj hss1
                  obtain ⟨z, hzs, hzs1⟩ := hNM1_F s.1 s₁.1 hss1 (by rw [hφs, hφs1]; exact hne_s)
                  rw [hφs] at hzs; rw [hφs1] at hzs1
                  have hadj : G_U'.adj.Adj s.1 s₁.1 := ⟨hne_s, (s.1, s₁.1), by
                    simp only [G_U', List.mem_flatMap, List.mem_filterMap, Finset.mem_toList]
                    refine ⟨s.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s.2, hsW⟩),
                      s₁.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s₁.2, hs1W⟩), ?_⟩
                    split_ifs with hc
                    · rfl
                    · exact absurd ⟨hne_s, z, hzs, hzs1⟩ hc, Or.inl ⟨rfl, rfl⟩⟩
                  exact (SimpleGraph.Adj.reachable (show (G_U'.adj.induce (U' : Set ℕ)).Adj
                    ⟨s.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s.2, hsW⟩)⟩
                    ⟨s₁.1, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨s₁.2, hs1W⟩)⟩ from hadj)).trans (ih hs1W heW)
            exact hwalk q htW hw₀W
        exact (hto a).trans (hto b).symm
      obtain ⟨NM_2, hNM2, hχ2, _, hadj2⟩ :=
        NM_1.contract_connectedSet hNM1 hχ1 hGU'_adj (Finset.mem_insert_self w_id (U \ W)) hGU'_conn
      refine ⟨NM_2, hNM2, hχ2, fun u v huv hne_φ => ?_⟩
      -- Every vertex `t ∉ U` with `t < F.n` has `t ∈ W' ↔ t ∈ W`, and `φW F.n = w_id`!
      have hW'_of_notU : ∀ t < F.n, t ∉ U → (t ∈ W' ↔ t ∈ W) := by
        intro t ht_lt htU
        simp only [W', Finset.mem_image, mapQ]
        constructor
        · rintro ⟨w, hwW, hEq⟩
          split_ifs at hEq with hwU
          · omega
          · exact hEq ▸ hwW
        · intro htW; exact ⟨t, htW, by simp [htU]⟩
      have hφW_notU : ∀ t < F.n, t ∉ U → φW t = φF t ∧ (φW t ∉ U' ∨ φW t = w_id) := by
        intro t ht_lt htU
        have hiff := hW'_of_notU t ht_lt htU
        by_cases htW : t ∈ W
        · exact ⟨by simp [φW, φF, htW, hiff.mpr htW], Or.inr (by simp [φW, hiff.mpr htW])⟩
        · have h1 : φW t = t := by simp [φW, show t ∉ W' from mt hiff.mp htW]
          have h2 : φF t = t := by simp [φF, htW]
          refine ⟨h1.trans h2.symm, Or.inl ?_⟩
          rw [h1]; simp only [U', Finset.mem_insert, Finset.mem_sdiff, not_or]
          exact ⟨by dsimp [w_id]; omega, fun h => htU h.1⟩
      have hφW_Fn : φW F.n = w_id := by simp [φW, hFn_W']
      rw [suffixQuotient_adj_iff] at huv
      rcases huv with ⟨hu_lt, hv_lt, huU, hvU, huvF⟩ | ⟨hu_lt, huU, rfl, w, hwU, huwF⟩ | ⟨hv_lt, hvU, rfl, w, hwU, hvwF⟩
      · obtain ⟨hu_eq, hu_ok⟩ := hφW_notU u hu_lt huU
        obtain ⟨hv_eq, hv_ok⟩ := hφW_notU v hv_lt hvU
        obtain ⟨z1, hz1u, hz1v⟩ := hNM1_F u v huvF (by rw [← hu_eq, ← hv_eq]; exact hne_φ)
        rw [← hu_eq] at hz1u; rw [← hv_eq] at hz1v
        exact hadj2 _ _ hne_φ hu_ok hv_ok ⟨z1, Or.inl hz1u, Or.inl hz1v⟩
      · obtain ⟨hu_eq, hu_ok⟩ := hφW_notU u hu_lt huU
        have hu_notW : u ∉ W := fun huW => hne_φ (by rw [hu_eq, hφW_Fn]; simp [φF, huW])
        have hφu : φF u = u := by simp [φF, hu_notW]
        have hne_uw : φF u ≠ φF w := by
          rw [hφu]; by_cases hwW : w ∈ W
          · simp [φF, hwW]; dsimp [w_id]; omega
          · simp [φF, hwW]; exact fun h => huU (h ▸ hwU)
        obtain ⟨z1, hz1u, hz1w⟩ := hNM1_F u w huwF hne_uw
        have hφw_U' : φF w ∈ U' := by
          by_cases hwW : w ∈ W
          · simp [φF, hwW, U']
          · simp [φF, hwW, U', Finset.mem_sdiff.mpr ⟨hwU, hwW⟩]
        exact hadj2 _ _ hne_φ hu_ok (Or.inr hφW_Fn)
          ⟨z1, Or.inl (hu_eq ▸ hz1u), Or.inr ⟨hφW_Fn, φF w, hφw_U', hz1w⟩⟩
      · obtain ⟨hv_eq, hv_ok⟩ := hφW_notU v hv_lt hvU
        have hv_notW : v ∉ W := fun hvW => hne_φ (by rw [hv_eq, hφW_Fn]; simp [φF, hvW])
        have hφv : φF v = v := by simp [φF, hv_notW]
        have hne_wv : φF w ≠ φF v := by
          rw [hφv]; by_cases hwW : w ∈ W
          · simp [φF, hwW]; dsimp [w_id]; omega
          · simp [φF, hwW]; exact fun h => hvU (h.symm ▸ hwU)
        obtain ⟨z1, hz1w, hz1v⟩ := hNM1_F w v hvwF.symm hne_wv
        have hφw_U' : φF w ∈ U' := by
          by_cases hwW : w ∈ W
          · simp [φF, hwW, U']
          · simp [φF, hwW, U', Finset.mem_sdiff.mpr ⟨hwU, hwW⟩]
        exact hadj2 _ _ hne_φ (Or.inr hφW_Fn) hv_ok
          ⟨z1, Or.inr ⟨hφW_Fn, φF w, hφw_U', hz1w⟩, Or.inl (hv_eq ▸ hz1v)⟩

/-! ## Part 3: Finding a `W'`-free `l × l` subgrid in each quadrant -/

/-- In a `grid N N` minor model `M_big` in `Q` with no `W'`-rooted `grid p p` minor model, every
`(p * l) × (p * l)` quadrant contains an `l × l` block completely disjoint from `W'`
(Section 9). -/
private theorem find_clean_subgrid_in_quadrant {p l N R₀ C₀ : ℕ} {Q : Graph} {M_big : MinorModel}
    {W' : Finset ℕ}
    (hp : 1 ≤ p) (hl : 1 ≤ l)
    (hR : R₀ + p * l ≤ N) (hC : C₀ + p * l ≤ N)
    (hMbig : M_big.IsModel (grid N N) Q)
    (hno_root : ¬ ∃ M_p : MinorModel, M_p.IsModel (grid p p) Q ∧ M_p.IsRootedIn (grid p p) (W' : Set ℕ)) :
    ∃ a < p, ∃ b < p, ∀ r < l, ∀ c < l,
      ∀ v ∈ M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c)), v ∉ W' := by
  classical
  by_contra hall
  push Not at hall
  have hMbig_adj : ∀ {g₁ g₂ : ℕ}, (grid N N).adj.Adj g₁ g₂ →
      ∃ u ∈ M_big.branchSet g₁, ∃ v ∈ M_big.branchSet g₂, Q.adj.Adj u v := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, u, hu, v, hv, hjoin⟩ := hMbig.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid N N _ (List.getElem_mem hk)
    change u ∈ M_big.branchSet ((grid N N).edges[k]'hk).1 at hu
    change v ∈ M_big.branchSet ((grid N N).edges[k]'hk).2 at hv
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hu; rw [h2] at hv
      have huv : u ≠ v := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) hu (hEq ▸ hv)
      exact ⟨u, hu, v, hv, ⟨huv, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at hu; rw [h2] at hv
      have hvu : v ≠ u := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hv (hEq ▸ hu)
      exact ⟨v, hv, u, hu, ⟨hvu, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  -- Merge each `l × l` block `(a, b)` into one branch of a `W'`-rooted `grid p p` minor model!
  let brList : List (List ℕ) := List.ofFn fun z : Fin (p * p) =>
    let a := z.1 / p
    let b := z.1 % p
    ((List.range l).flatMap fun r => (List.range l).flatMap fun c =>
      M_big.branch.getD (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c)) []).dedup
  have hbr_mem : ∀ z (hz : z < p * p) (v : ℕ),
      v ∈ brList.getD z [] ↔
        ∃ r < l, ∃ c < l, v ∈ M_big.branchSet (gridVertex N (R₀ + (z / p) * l + r) (C₀ + (z % p) * l + c)) := by
    intro z hz v
    rw [List.getD_eq_getElem _ _ (by simp [brList, hz])]
    simp only [brList, List.getElem_ofFn, List.mem_dedup, List.mem_flatMap, List.mem_range,
      MinorModel.branchSet, Set.mem_ofPred_eq]
  have hcell_lt : ∀ a < p, ∀ b < p, ∀ r < l, ∀ c < l,
      R₀ + a * l + r < N ∧ C₀ + b * l + c < N := fun a ha b hb r hr c hc => by
    have h1 : (a + 1) * l ≤ p * l := Nat.mul_le_mul_right l ha
    have h2 : (b + 1) * l ≤ p * l := Nat.mul_le_mul_right l hb
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    exact ⟨by omega, by omega⟩
  have hdiv_lt : ∀ z < p * p, z / p < p := fun z hz => (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr hz
  have hmod_lt : ∀ z, z % p < p := fun z => Nat.mod_lt z (by omega)
  -- For each edge `j` of `grid p p`, find an edge of `Q` between the two merged blocks.
  have hedge_ex : ∀ j : Fin (grid p p).m,
      ∃ idx : Fin Q.m,
        ∃ u ∈ brList.getD ((grid p p).edge j).1 [],
          ∃ v ∈ brList.getD ((grid p p).edge j).2 [],
            Joins (Q.edge idx) u v := by
    intro j
    have he := List.getElem_mem j.2
    change ((grid p p).edge j) ∈ (grid p p).edges at he
    simp only [grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨a, ha, b, hb, hEq⟩ | ⟨a, ha, b, hb, hEq⟩
    · have h1 : ((grid p p).edge j).1 = gridVertex p a b := congrArg Prod.fst hEq.symm
      have h2 : ((grid p p).edge j).2 = gridVertex p a (b + 1) := congrArg Prod.snd hEq.symm
      have hdiv1 : gridVertex p a b / p = a := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod1 : gridVertex p a b % p = b := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : gridVertex p a (b + 1) / p = a := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod2 : gridVertex p a (b + 1) % p = b + 1 := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hbd1 := hcell_lt a ha b (by omega) 0 (by omega) (l - 1) (by omega)
      have hbd2 := hcell_lt a ha (b + 1) (by omega) 0 (by omega) 0 (by omega)
      have hcol_eq : C₀ + b * l + (l - 1) + 1 = C₀ + (b + 1) * l + 0 := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hadjN : (grid N N).adj.Adj (gridVertex N (R₀ + a * l + 0) (C₀ + b * l + (l - 1)))
          (gridVertex N (R₀ + a * l + 0) (C₀ + (b + 1) * l + 0)) := by
        rw [← hcol_eq]; exact grid_adj_horiz hbd1.1 (by omega)
      obtain ⟨u, hu, v, hv, huvQ⟩ := hMbig_adj hadjN
      obtain ⟨_, e, heQ, hJ⟩ := huvQ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
      exact ⟨⟨idx, hidx⟩, u, (hbr_mem _ (by rw [h1]; exact gridVertex_lt ha (by omega)) u).mpr
        ⟨0, by omega, l - 1, by omega, by rw [h1, hdiv1, hmod1]; exact hu⟩,
        v, (hbr_mem _ (by rw [h2]; exact gridVertex_lt ha (by omega)) v).mpr
        ⟨0, by omega, 0, by omega, by rw [h2, hdiv2, hmod2]; exact hv⟩, hJ⟩
    · have h1 : ((grid p p).edge j).1 = gridVertex p a b := congrArg Prod.fst hEq.symm
      have h2 : ((grid p p).edge j).2 = gridVertex p (a + 1) b := congrArg Prod.snd hEq.symm
      have hdiv1 : gridVertex p a b / p = a := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hmod1 : gridVertex p a b % p = b := by
        unfold gridVertex; rw [Nat.mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hdiv2 : gridVertex p (a + 1) b / p = a + 1 := by
        unfold gridVertex; rw [Nat.mul_comm (a + 1) p, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hb, Nat.add_zero]
      have hmod2 : gridVertex p (a + 1) b % p = b := by
        unfold gridVertex; rw [Nat.mul_comm (a + 1) p, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hbd1 := hcell_lt a (by omega) b hb (l - 1) (by omega) 0 (by omega)
      have hbd2 := hcell_lt (a + 1) (by omega) b hb 0 (by omega) 0 (by omega)
      have hrow_eq : R₀ + a * l + (l - 1) + 1 = R₀ + (a + 1) * l + 0 := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hadjN : (grid N N).adj.Adj (gridVertex N (R₀ + a * l + (l - 1)) (C₀ + b * l + 0))
          (gridVertex N (R₀ + (a + 1) * l + 0) (C₀ + b * l + 0)) := by
        rw [← hrow_eq]; exact grid_adj_vert (by omega) hbd1.2
      obtain ⟨u, hu, v, hv, huvQ⟩ := hMbig_adj hadjN
      obtain ⟨_, e, heQ, hJ⟩ := huvQ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
      exact ⟨⟨idx, hidx⟩, u, (hbr_mem _ (by rw [h1]; exact gridVertex_lt (by omega) hb) u).mpr
        ⟨l - 1, by omega, 0, by omega, by rw [h1, hdiv1, hmod1]; exact hu⟩,
        v, (hbr_mem _ (by rw [h2]; exact gridVertex_lt (by omega) hb) v).mpr
        ⟨0, by omega, 0, by omega, by rw [h2, hdiv2, hmod2]; exact hv⟩, hJ⟩
  let M_p : MinorModel :=
    { branch := brList
      edge := List.ofFn fun j : Fin (grid p p).m => (hedge_ex j).choose.1 }
  apply hno_root
  refine ⟨M_p, ⟨by simp [M_p, brList, grid], by simp [M_p], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz v hv
    obtain ⟨r, hr, c, hc, hv'⟩ := (hbr_mem z hz v).mp hv
    have hbd := hcell_lt _ (hdiv_lt z hz) _ (hmod_lt z) r hr c hc
    exact hMbig.2.2.1 _ (gridVertex_lt hbd.1 hbd.2) v hv'
  · intro z hz
    let a := z / p; let b := z % p
    have ha : a < p := hdiv_lt z hz; have hb : b < p := hmod_lt z
    have hbd0 := hcell_lt a ha b hb 0 (by omega) 0 (by omega)
    obtain ⟨⟨v₀, hv₀⟩⟩ := (hMbig.2.2.2.1 _ (gridVertex_lt hbd0.1 hbd0.2)).nonempty
    refine { nonempty := ⟨⟨v₀, (hbr_mem z hz v₀).mpr ⟨0, by omega, 0, by omega, hv₀⟩⟩⟩, preconnected := fun x y => ?_ }
    have hsame_cell : ∀ r (hr : r < l) c (hc : c < l) (u₁ u₂ : ℕ)
        (h1 : u₁ ∈ M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c)))
        (h2 : u₂ ∈ M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c))),
        (Q.adj.induce (M_p.branchSet z)).Reachable
          ⟨u₁, (hbr_mem z hz u₁).mpr ⟨r, hr, c, hc, h1⟩⟩
          ⟨u₂, (hbr_mem z hz u₂).mpr ⟨r, hr, c, hc, h2⟩⟩ := by
      intro r hr c hc u₁ u₂ h1 h2
      have hbd := hcell_lt a ha b hb r hr c hc
      obtain ⟨w⟩ := (hMbig.2.2.2.1 _ (gridVertex_lt hbd.1 hbd.2)).preconnected ⟨u₁, h1⟩ ⟨u₂, h2⟩
      let hom : (Q.adj.induce (M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c)))) →g
          (Q.adj.induce (M_p.branchSet z)) :=
        { toFun := fun t => ⟨t.1, (hbr_mem z hz t.1).mpr ⟨r, hr, c, hc, t.2⟩⟩, map_rel' := fun h => h }
      exact ⟨w.map hom⟩
    -- Every `(r, c)` in `[0, l) × [0, l)` reaches `(0, 0)` in `M_p.branchSet z`!
    have hto00 : ∀ r (hr : r < l) c (hc : c < l) (u : ℕ)
        (hu : u ∈ M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + c))),
        (Q.adj.induce (M_p.branchSet z)).Reachable
          ⟨u, (hbr_mem z hz u).mpr ⟨r, hr, c, hc, hu⟩⟩
          ⟨v₀, (hbr_mem z hz v₀).mpr ⟨0, by omega, 0, by omega, hv₀⟩⟩ := by
      -- First walk left to `c = 0`, then walk up to `r = 0`.
      have hcol0 : ∀ r (hr : r < l) (u : ℕ)
          (hu : u ∈ M_big.branchSet (gridVertex N (R₀ + a * l + r) (C₀ + b * l + 0))),
          (Q.adj.induce (M_p.branchSet z)).Reachable
            ⟨u, (hbr_mem z hz u).mpr ⟨r, hr, 0, by omega, hu⟩⟩
            ⟨v₀, (hbr_mem z hz v₀).mpr ⟨0, by omega, 0, by omega, hv₀⟩⟩ := by
        intro r; induction r with
        | zero => intro _ u hu; exact hsame_cell 0 (by omega) 0 (by omega) u v₀ hu hv₀
        | succ r ih =>
          intro hr u hu
          have hbd := hcell_lt a ha b hb (r + 1) hr 0 (by omega)
          obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := hMbig_adj
            (grid_adj_vert (r := N) (c := N) (by omega : R₀ + a * l + r + 1 < N) hbd.2)
          have hstep : (Q.adj.induce (M_p.branchSet z)).Adj
              ⟨u₂, (hbr_mem z hz u₂).mpr ⟨r + 1, hr, 0, by omega, hu₂⟩⟩
              ⟨u₁, (hbr_mem z hz u₁).mpr ⟨r, by omega, 0, by omega, hu₁⟩⟩ := h12.symm
          exact ((hsame_cell (r + 1) hr 0 (by omega) u u₂ hu hu₂).trans hstep.reachable).trans (ih (by omega) u₁ hu₁)
      intro r hr c; induction c with
      | zero => intro _ u hu; exact hcol0 r hr u hu
      | succ c ih =>
        intro hc u hu
        have hbd := hcell_lt a ha b hb r hr (c + 1) hc
        obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := hMbig_adj
          (grid_adj_horiz (r := N) (c := N) hbd.1 (by omega : C₀ + b * l + c + 1 < N))
        have hstep : (Q.adj.induce (M_p.branchSet z)).Adj
            ⟨u₂, (hbr_mem z hz u₂).mpr ⟨r, hr, c + 1, hc, hu₂⟩⟩
            ⟨u₁, (hbr_mem z hz u₁).mpr ⟨r, hr, c, by omega, hu₁⟩⟩ := h12.symm
        exact ((hsame_cell r hr (c + 1) hc u u₂ hu hu₂).trans hstep.reachable).trans (ih (by omega) u₁ hu₁)
    obtain ⟨rx, hrx, cx, hcx, hxv⟩ := (hbr_mem z hz x.1).mp x.2
    obtain ⟨ry, hry, cy, hcy, hyv⟩ := (hbr_mem z hz y.1).mp y.2
    exact (hto00 rx hrx cx hcx x.1 hxv).trans (hto00 ry hry cy hcy y.1 hyv).symm
  · intro z₁ hz₁ z₂ hz₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    obtain ⟨r1, hr1, c1, hc1, h1⟩ := (hbr_mem z₁ hz₁ v).mp hv1
    obtain ⟨r2, hr2, c2, hc2, h2⟩ := (hbr_mem z₂ hz₂ v).mp hv2
    have hbd1 := hcell_lt _ (hdiv_lt z₁ hz₁) _ (hmod_lt z₁) r1 hr1 c1 hc1
    have hbd2 := hcell_lt _ (hdiv_lt z₂ hz₂) _ (hmod_lt z₂) r2 hr2 c2 hc2
    have hne_g : gridVertex N (R₀ + (z₁ / p) * l + r1) (C₀ + (z₁ % p) * l + c1) ≠
        gridVertex N (R₀ + (z₂ / p) * l + r2) (C₀ + (z₂ % p) * l + c2) := by
      intro hEq
      have ⟨hre, hce⟩ := gridVertex_inj hbd1.2 hbd2.2 hEq
      have ha_eq : z₁ / p = z₂ / p := by
        have hmul : (z₁ / p) * l + r1 = (z₂ / p) * l + r2 := by omega
        have h1' : ((z₁ / p) * l + r1) / l = z₁ / p := by
          rw [Nat.mul_comm _ l, Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hr1, Nat.add_zero]
        have h2' : ((z₂ / p) * l + r2) / l = z₂ / p := by
          rw [Nat.mul_comm _ l, Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hr2, Nat.add_zero]
        rw [← h1', ← h2', hmul]
      have hb_eq : z₁ % p = z₂ % p := by
        have hmul : (z₁ % p) * l + c1 = (z₂ % p) * l + c2 := by omega
        have h1' : ((z₁ % p) * l + c1) / l = z₁ % p := by
          rw [Nat.mul_comm _ l, Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hc1, Nat.add_zero]
        have h2' : ((z₂ % p) * l + c2) / l = z₂ % p := by
          rw [Nat.mul_comm _ l, Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hc2, Nat.add_zero]
        rw [← h1', ← h2', hmul]
      exact hne (by rw [← Nat.div_add_mod z₁ p, ← Nat.div_add_mod z₂ p, ha_eq, hb_eq])
    exact Set.disjoint_left.mp (hMbig.2.2.2.2.1 _ (gridVertex_lt hbd1.1 hbd1.2) _ (gridVertex_lt hbd2.1 hbd2.2) hne_g) h1 h2
  · intro j
    have hget : M_p.edge.getD j.1 0 = (hedge_ex j).choose.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [M_p])]; simp [M_p]
    refine ⟨by rw [hget]; exact (hedge_ex j).choose.2, ?_⟩
    obtain ⟨u, hu, v, hv, hJ⟩ := (hedge_ex j).choose_spec
    have hfin : (⟨M_p.edge.getD j.1 0, by rw [hget]; exact (hedge_ex j).choose.2⟩ : Fin Q.m) = (hedge_ex j).choose :=
      Fin.ext hget
    exact ⟨u, hu, v, hv, by rw [hfin]; exact hJ⟩
  · intro z hz
    obtain ⟨r, hr, c, hc, w, hw_br, hwW⟩ := hall (z / p) (hdiv_lt z hz) (z % p) (hmod_lt z)
    exact ⟨w, (hbr_mem z hz w).mpr ⟨r, hr, c, hc, hw_br⟩, hwW⟩

/-! ## Part 4: Frame separates from centre across the middle `h`-perimeter -/

/-- Extract a `grid m m` submodel shifted by `(R₀, C₀)` from a `grid N N` minor model. -/
private theorem extract_subgrid_model {N m R₀ C₀ : ℕ} {Q : Graph} {M_big : MinorModel}
    (hR : R₀ + m ≤ N) (hC : C₀ + m ≤ N)
    (hMbig : M_big.IsModel (grid N N) Q) :
    ∃ M_sub : MinorModel,
      M_sub.IsModel (grid m m) Q ∧
      ∀ r < m, ∀ c < m, M_sub.branchSet (gridVertex m r c) = M_big.branchSet (gridVertex N (R₀ + r) (C₀ + c)) := by
  classical
  have hMbig_adj : ∀ {g₁ g₂ : ℕ}, (grid N N).adj.Adj g₁ g₂ →
      ∃ u ∈ M_big.branchSet g₁, ∃ v ∈ M_big.branchSet g₂, Q.adj.Adj u v := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, u, hu, v, hv, hjoin⟩ := hMbig.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid N N _ (List.getElem_mem hk)
    change u ∈ M_big.branchSet ((grid N N).edges[k]'hk).1 at hu
    change v ∈ M_big.branchSet ((grid N N).edges[k]'hk).2 at hv
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hu; rw [h2] at hv
      have huv : u ≠ v := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) hu (hEq ▸ hv)
      exact ⟨u, hu, v, hv, ⟨huv, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at hu; rw [h2] at hv
      have hvu : v ≠ u := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hv (hEq ▸ hu)
      exact ⟨v, hv, u, hu, ⟨hvu, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  let br : List (List ℕ) := List.ofFn fun z : Fin (m * m) =>
    M_big.branch.getD (gridVertex N (R₀ + z.1 / m) (C₀ + z.1 % m)) []
  have hbr_eq : ∀ z (hz : z < m * m),
      br.getD z [] = M_big.branch.getD (gridVertex N (R₀ + z / m) (C₀ + z % m)) [] := fun z hz => by
    rw [List.getD_eq_getElem _ _ (by simp [br, hz])]; simp [br]
  have hm_pos : ∀ z < m * m, 0 < m := fun z hz => by
    by_contra h; rw [show m = 0 by omega] at hz; simp at hz
  have hedge_ex : ∀ j : Fin (grid m m).m,
      ∃ idx : Fin Q.m,
        ∃ u ∈ br.getD ((grid m m).edge j).1 [],
          ∃ v ∈ br.getD ((grid m m).edge j).2 [],
            Joins (Q.edge idx) u v := by
    intro j
    have he := List.getElem_mem j.2
    change ((grid m m).edge j) ∈ (grid m m).edges at he
    simp only [grid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨r, hr, c, hc, hEq⟩ | ⟨r, hr, c, hc, hEq⟩
    · have h1 : ((grid m m).edge j).1 = gridVertex m r c := congrArg Prod.fst hEq.symm
      have h2 : ((grid m m).edge j).2 = gridVertex m r (c + 1) := congrArg Prod.snd hEq.symm
      have hd1 : gridVertex m r c / m = r := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm1 : gridVertex m r c % m = c := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hd2 : gridVertex m r (c + 1) / m = r := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hm2 : gridVertex m r (c + 1) % m = c + 1 := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨u, hu, v, hv, huvQ⟩ := hMbig_adj (grid_adj_horiz (r := N) (c := N) (by omega : R₀ + r < N) (by omega : C₀ + c + 1 < N))
      obtain ⟨_, e, heQ, hJ⟩ := huvQ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
      exact ⟨⟨idx, hidx⟩, u, by rw [hbr_eq _ (by rw [h1]; exact gridVertex_lt hr (by omega)), h1, hd1, hm1]; exact hu,
        v, by rw [hbr_eq _ (by rw [h2]; exact gridVertex_lt hr (by omega)), h2, hd2, hm2, show C₀ + (c + 1) = C₀ + c + 1 by omega]; exact hv, hJ⟩
    · have h1 : ((grid m m).edge j).1 = gridVertex m r c := congrArg Prod.fst hEq.symm
      have h2 : ((grid m m).edge j).2 = gridVertex m (r + 1) c := congrArg Prod.snd hEq.symm
      have hd1 : gridVertex m r c / m = r := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
      have hm1 : gridVertex m r c % m = c := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hd2 : gridVertex m (r + 1) c / m = r + 1 := by unfold gridVertex; rw [Nat.mul_comm (r + 1) m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
      have hm2 : gridVertex m (r + 1) c % m = c := by unfold gridVertex; rw [Nat.mul_comm (r + 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      obtain ⟨u, hu, v, hv, huvQ⟩ := hMbig_adj (grid_adj_vert (r := N) (c := N) (by omega : R₀ + r + 1 < N) (by omega : C₀ + c < N))
      obtain ⟨_, e, heQ, hJ⟩ := huvQ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp heQ
      exact ⟨⟨idx, hidx⟩, u, by rw [hbr_eq _ (by rw [h1]; exact gridVertex_lt (by omega) hc), h1, hd1, hm1]; exact hu,
        v, by rw [hbr_eq _ (by rw [h2]; exact gridVertex_lt (by omega) hc), h2, hd2, hm2, show R₀ + (r + 1) = R₀ + r + 1 by omega]; exact hv, hJ⟩
  let M_sub : MinorModel :=
    { branch := br
      edge := List.ofFn fun j : Fin (grid m m).m => (hedge_ex j).choose.1 }
  refine ⟨M_sub, ⟨by simp [M_sub, br, grid], by simp [M_sub], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz v hv
    have hp := hm_pos z hz
    have hd : z / m < m := (Nat.div_lt_iff_lt_mul hp).mpr hz
    have hmd : z % m < m := Nat.mod_lt z hp
    change v ∈ br.getD z [] at hv; rw [hbr_eq z hz] at hv
    exact hMbig.2.2.1 _ (gridVertex_lt (by omega) (by omega)) v hv
  · intro z hz
    have hp := hm_pos z hz
    have hd : z / m < m := (Nat.div_lt_iff_lt_mul hp).mpr hz
    have hmd : z % m < m := Nat.mod_lt z hp
    have hset : M_sub.branchSet z = M_big.branchSet (gridVertex N (R₀ + z / m) (C₀ + z % m)) := by
      ext v; simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M_sub]; rw [hbr_eq z hz]
    rw [hset]; exact hMbig.2.2.2.1 _ (gridVertex_lt (by omega) (by omega))
  · intro z₁ hz₁ z₂ hz₂ hne
    have hp := hm_pos z₁ hz₁
    have hd1 : z₁ / m < m := (Nat.div_lt_iff_lt_mul hp).mpr hz₁; have hm1 : z₁ % m < m := Nat.mod_lt z₁ hp
    have hd2 : z₂ / m < m := (Nat.div_lt_iff_lt_mul hp).mpr hz₂; have hm2 : z₂ % m < m := Nat.mod_lt z₂ hp
    have h1 : M_sub.branchSet z₁ = M_big.branchSet (gridVertex N (R₀ + z₁ / m) (C₀ + z₁ % m)) := by
      ext v; simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M_sub]; rw [hbr_eq z₁ hz₁]
    have h2 : M_sub.branchSet z₂ = M_big.branchSet (gridVertex N (R₀ + z₂ / m) (C₀ + z₂ % m)) := by
      ext v; simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M_sub]; rw [hbr_eq z₂ hz₂]
    rw [h1, h2]
    refine hMbig.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (gridVertex_lt (by omega) (by omega)) fun hEq => hne ?_
    have ⟨hre, hce⟩ := gridVertex_inj (by omega : C₀ + z₁ % m < N) (by omega : C₀ + z₂ % m < N) hEq
    rw [← Nat.div_add_mod z₁ m, ← Nat.div_add_mod z₂ m, show z₁ / m = z₂ / m by omega, show z₁ % m = z₂ % m by omega]
  · intro j
    have hget : M_sub.edge.getD j.1 0 = (hedge_ex j).choose.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [M_sub])]; simp [M_sub]
    refine ⟨by rw [hget]; exact (hedge_ex j).choose.2, ?_⟩
    obtain ⟨u, hu, v, hv, hJ⟩ := (hedge_ex j).choose_spec
    have hfin : (⟨M_sub.edge.getD j.1 0, by rw [hget]; exact (hedge_ex j).choose.2⟩ : Fin Q.m) = (hedge_ex j).choose :=
      Fin.ext hget
    exact ⟨u, hu, v, hv, by rw [hfin]; exact hJ⟩
  · intro r hr c hc
    have hz : gridVertex m r c < m * m := gridVertex_lt hr hc
    have hd : gridVertex m r c / m = r := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
    have hm : gridVertex m r c % m = c := by unfold gridVertex; rw [Nat.mul_comm r m, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    ext v; simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M_sub]; rw [hbr_eq _ hz, hd, hm]

private theorem cw_crosses_of_cycle_reindexing {u v : List ℕ}
    (hL : 4 ≤ v.length) (hlen : u.length = v.length)
    (hu_nd : u.Nodup) (hv_nd : v.Nodup)
    (hmem : ∀ x, x ∈ u → x ∈ v)
    (hstep : ∀ i : Fin u.length,
      let a := v.idxOf u[i]
      let b := v.idxOf (u[(i.1 + 1) % u.length]'(Nat.mod_lt _ (Fin.pos i)))
      b = (a + 1) % v.length ∨ a = (b + 1) % v.length)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ v) (ha₂ : a₂ ∈ v) (hb₁ : b₁ ∈ v) (hb₂ : b₂ ∈ v)
    (hcross : Crosses v a₁ a₂ b₁ b₂) :
    Crosses u a₁ a₂ b₁ b₂ := by
  let L := v.length
  let pos (k : ℕ) (hk : k < L) : ℕ := v.idxOf (u[k]'(by omega))
  have hpos_lt : ∀ k hk, pos k hk < L := fun k hk =>
    List.idxOf_lt_length_iff.mpr (hmem _ (List.getElem_mem _))
  have hpos_inj : ∀ k₁ hk₁ k₂ hk₂, pos k₁ hk₁ = pos k₂ hk₂ → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ hEq => by
    have h1 : v[pos k₁ hk₁]'(hpos_lt k₁ hk₁) = u[k₁]'(by omega) := List.getElem_idxOf _
    have h2 : v[pos k₂ hk₂]'(hpos_lt k₂ hk₂) = u[k₂]'(by omega) := List.getElem_idxOf _
    have huEq : u[k₁]'(by omega) = u[k₂]'(by omega) := by rw [← h1, ← h2]; congr 1
    exact (List.Nodup.getElem_inj_iff hu_nd).mp huEq
  have hstep0 := hstep ⟨0, by omega⟩
  simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < u.length by omega)] at hstep0
  let s := pos 0 (by omega)
  have hs_lt : s < L := hpos_lt 0 (by omega)
  have hdir : (∀ k (hk : k < L), pos k hk = (s + k) % L) ∨
      (∀ k (hk : k < L), pos k hk = (s + L - k) % L) := by
    have hmod_cancel : ∀ a b : ℕ, a < L → b < L → (a + 1) % L = (b + 1) % L → a = b := by
      intro a b ha hb hEq
      by_cases h1 : a + 1 < L <;> by_cases h2 : b + 1 < L
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
      · have h2e : b + 1 = L := by omega
        rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hEq; omega
      · have h1e : a + 1 = L := by omega
        rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hEq; omega
      · omega
    rcases hstep0 with hf | hb
    · left
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp [s, Nat.mod_eq_of_lt hs_lt]
        | 1 => simpa [pos, s] using hf
        | m + 2 =>
          have hm1 : pos (m + 1) (by omega) = (s + (m + 1)) % L := ih (m + 1) (by omega) (by omega)
          have hm0 : pos m (by omega) = (s + m) % L := ih m (by omega) (by omega)
          have hst := hstep ⟨m + 1, by omega⟩
          simp only [Nat.mod_eq_of_lt (show m + 1 + 1 < u.length by omega)] at hst
          have hst' : pos (m + 2) hk = (pos (m + 1) (by omega) + 1) % L ∨
              pos (m + 1) (by omega) = (pos (m + 2) hk + 1) % L := hst
          rcases hst' with hfwd | hbwd
          · rw [hfwd, hm1, Nat.mod_add_mod, Nat.add_assoc]
          · exfalso
            have hmod_eq : (pos (m + 2) hk + 1) % L = (pos m (by omega) + 1) % L := by
              rw [← hbwd, hm1, hm0, Nat.mod_add_mod, Nat.add_assoc]
            have hEq_pos := hmod_cancel _ _ (hpos_lt (m + 2) hk) (hpos_lt m (by omega)) hmod_eq
            have := hpos_inj (m + 2) hk m (by omega) hEq_pos; omega
    · right
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => simp [s, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        | 1 =>
          have h1 : (pos 1 hk + 1) % L = ((s + L - 1) % L + 1) % L := by
            rw [Nat.mod_add_mod, show s + L - 1 + 1 = s + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hs_lt]; exact hb.symm
          exact hmod_cancel _ _ (hpos_lt 1 hk) (Nat.mod_lt _ (by omega)) h1
        | m + 2 =>
          have hm1 : pos (m + 1) (by omega) = (s + L - (m + 1)) % L := ih (m + 1) (by omega) (by omega)
          have hm0 : pos m (by omega) = (s + L - m) % L := ih m (by omega) (by omega)
          have hst := hstep ⟨m + 1, by omega⟩
          simp only [Nat.mod_eq_of_lt (show m + 1 + 1 < u.length by omega)] at hst
          have hst' : pos (m + 2) hk = (pos (m + 1) (by omega) + 1) % L ∨
              pos (m + 1) (by omega) = (pos (m + 2) hk + 1) % L := hst
          rcases hst' with hfwd | hbwd
          · exfalso
            have hEq_pos : pos (m + 2) hk = pos m (by omega) := by
              rw [hfwd, hm1, hm0, Nat.mod_add_mod]
              congr 1; omega
            have := hpos_inj (m + 2) hk m (by omega) hEq_pos; omega
          · have h1 : (pos (m + 2) hk + 1) % L = ((s + L - (m + 2)) % L + 1) % L := by
              rw [Nat.mod_add_mod, show s + L - (m + 2) + 1 = s + L - (m + 1) by omega]
              exact hbwd.symm.trans hm1
            exact hmod_cancel _ _ (hpos_lt (m + 2) hk) (Nat.mod_lt _ (by omega)) h1
  have hv_mem_u : ∀ x ∈ v, x ∈ u := by
    have hsub : u.toFinset ⊆ v.toFinset := fun x hx => List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : u.toFinset.card = v.toFinset.card := by
      rw [List.toFinset_card_of_nodup hu_nd, List.toFinset_card_of_nodup hv_nd, hlen]
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x hx; exact List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hx)
  have hrel : ∀ x ∈ v,
      (∀ k hk, pos k hk = (s + k) % L) → v.idxOf x = (s + u.idxOf x) % L := fun x hx hf => by
    have hx_u := hv_mem_u x hx
    have hlt := List.idxOf_lt_length_iff.mpr hx_u
    have := hf (u.idxOf x) (by omega)
    dsimp only [pos] at this; rw [List.getElem_idxOf] at this; exact this
  have hrel_rev : ∀ x ∈ v,
      (∀ k hk, pos k hk = (s + L - k) % L) → v.idxOf x = (s + L - u.idxOf x) % L := fun x hx hb => by
    have hx_u := hv_mem_u x hx
    have hlt := List.idxOf_lt_length_iff.mpr hx_u
    have := hb (u.idxOf x) (by omega)
    dsimp only [pos] at this; rw [List.getElem_idxOf] at this; exact this
  have hA1 := List.idxOf_lt_length_iff.mpr (hv_mem_u a₁ ha₁)
  have hA2 := List.idxOf_lt_length_iff.mpr (hv_mem_u a₂ ha₂)
  have hB1 := List.idxOf_lt_length_iff.mpr (hv_mem_u b₁ hb₁)
  have hB2 := List.idxOf_lt_length_iff.mpr (hv_mem_u b₂ hb₂)
  have hcb_shift : ∀ {x y z : ℕ}, x < L → y < L → z < L →
      CyclicBetween ((s + x) % L) ((s + y) % L) ((s + z) % L) → CyclicBetween x y z := by
    intro x y z hx hy hz hcb
    have hsh : ∀ t < L, (s + t) % L = if s + t < L then s + t else s + t - L := fun t ht => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · calc (s + t) % L = ((s + t - L) + L) % L := by congr 1; omega
          _ = (s + t - L) % L := Nat.add_mod_right _ _
          _ = s + t - L := Nat.mod_eq_of_lt (by omega)
    rw [hsh x hx, hsh y hy, hsh z hz] at hcb
    unfold CyclicBetween at hcb ⊢
    split_ifs at hcb ⊢ <;> omega
  have hcb_rev : ∀ {x y z : ℕ}, x < L → y < L → z < L →
      CyclicBetween ((s + L - x) % L) ((s + L - y) % L) ((s + L - z) % L) → CyclicBetween y x z := by
    intro x y z hx hy hz hcb
    have hrv : ∀ t < L, (s + L - t) % L = if t ≤ s then s - t else s + L - t := fun t ht => by
      split_ifs with hle
      · calc (s + L - t) % L = ((s - t) + L) % L := by congr 1; omega
          _ = (s - t) % L := Nat.add_mod_right _ _
          _ = s - t := Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hrv x hx, hrv y hy, hrv z hz] at hcb
    unfold CyclicBetween at hcb ⊢
    split_ifs at hcb ⊢ <;> omega
  unfold Crosses at hcross ⊢
  rcases hdir with hf | hb
  · rw [hrel a₁ ha₁ hf, hrel a₂ ha₂ hf, hrel b₁ hb₁ hf, hrel b₂ hb₂ hf] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hcb_shift (by omega) (by omega) (by omega) h1, hcb_shift (by omega) (by omega) (by omega) h2⟩
    · exact Or.inr ⟨hcb_shift (by omega) (by omega) (by omega) h1, hcb_shift (by omega) (by omega) (by omega) h2⟩
  · rw [hrel_rev a₁ ha₁ hb, hrel_rev a₂ ha₂ hb, hrel_rev b₁ hb₁ hb, hrel_rev b₂ hb₂ hb] at hcross
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨hcb_rev (by omega) (by omega) (by omega) h2, hcb_rev (by omega) (by omega) (by omega) h1⟩
    · exact Or.inl ⟨hcb_rev (by omega) (by omega) (by omega) h2, hcb_rev (by omega) (by omega) (by omega) h1⟩

set_option maxHeartbeats 1600000 in
/-- **Frame vs. centre separation across the middle `h`-perimeter of an `(h+2) × (h+2)` subgrid**
(Section 9): in any sphere `NodeMap` realizing all `Q`-adjacencies inside the
`(h + 2) × (h + 2)` subgrid `M_sq`, the outer frame `(0, c + 1)` and the centre `(c + 1, c + 1)`
lie on **opposite sides** of any flag-cycle `C_L` tracing a perimeter cycle in the original graph
`L` of the middle `h × h` subgrid `M_h`. -/
private theorem subgrid_frame_separates_center {p : ℕ} {Q : Graph}
    {M_sq M_h : MinorModel}
    (hMsq : M_sq.IsModel (grid (hParam p + 2) (hParam p + 2)) Q)
    (hMh : M_h.IsModel (grid (hParam p) (hParam p)) Q)
    (hMh_eq : ∀ r < hParam p, ∀ c < hParam p,
      M_h.branchSet (gridVertex (hParam p) r c) = M_sq.branchSet (gridVertex (hParam p + 2) (r + 1) (c + 1)))
    (L : PhysicalPerimeter Q (hParam p) 0 M_h)
    {NM : NodeMap} (hNM : NM.IsValid) (hχ : NM.eulerChar = 2)
    (hNM_sq : ∀ r₁ < hParam p + 2, ∀ c₁ < hParam p + 2, ∀ r₂ < hParam p + 2, ∀ c₂ < hParam p + 2,
      ∀ u ∈ M_sq.branchSet (gridVertex (hParam p + 2) r₁ c₁),
      ∀ v ∈ M_sq.branchSet (gridVertex (hParam p + 2) r₂ c₂),
      Q.adj.Adj u v → ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v)
    {C_L : List (Fin NM.F)} (hCL_cyc : NM.IsCycle C_L)
    (hCL_len : C_L.length = L.verts.length)
    (hCL_lab : ∀ i : Fin L.verts.length,
      NM.lab (C_L[i.1]'(by omega)) = some L.verts[i] ∧
      NM.lab (NM.t0 (C_L[i.1]'(by omega))) = some (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i))))
    {u_fr u_ctr : ℕ} {f_fr f_ctr : Fin NM.F}
    (hu_fr : u_fr ∈ M_sq.branchSet (gridVertex (hParam p + 2) 0 (gridCenterRow p + 1)))
    (hf_fr : NM.lab f_fr = some u_fr)
    (hu_ctr : u_ctr ∈ M_sq.branchSet (gridVertex (hParam p + 2) (gridCenterRow p + 1) (gridCenterRow p + 1)))
    (hf_ctr : NM.lab f_ctr = some u_ctr) :
    ¬ NM.SameFaceSide C_L f_fr f_ctr := by
  classical
  intro hSame
  let h := hParam p
  let l := h + 2
  let c := gridCenterRow p
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hL_nd : L.verts.Nodup := L.verts_nodup (by omega) hMh
  have hL_len8 : 8 ≤ L.verts.length := le_trans (ringLen_pos (by omega)) L.verts_len_ge
  have hMsq_adj : ∀ {g₁ g₂ : ℕ}, (grid l l).adj.Adj g₁ g₂ →
      ∃ a ∈ M_sq.branchSet g₁, ∃ b ∈ M_sq.branchSet g₂, Q.adj.Adj a b := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hMsq.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid l l _ (List.getElem_mem hk)
    change a ∈ M_sq.branchSet ((grid l l).edges[k]'hk).1 at ha
    change b ∈ M_sq.branchSet ((grid l l).edges[k]'hk).2 at hb
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
        (hMsq.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
      exact ⟨a, ha, b, hb, ⟨hab, Q.edge ⟨M_sq.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at ha; rw [h2] at hb
      have hba : b ≠ a := fun hEq => Set.disjoint_left.mp
        (hMsq.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
      exact ⟨b, hb, a, ha, ⟨hba, Q.edge ⟨M_sq.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  have hdisj_sq : ∀ {r1 c1 r2 c2 : ℕ}, r1 < l → c1 < l → r2 < l → c2 < l → (r1 ≠ r2 ∨ c1 ≠ c2) →
      Disjoint (M_sq.branchSet (gridVertex l r1 c1)) (M_sq.branchSet (gridVertex l r2 c2)) := by
    intro r1 c1 r2 c2 hr1 hc1 hr2 hc2 hne
    refine hMsq.2.2.2.2.1 _ (gridVertex_lt hr1 hc1) _ (gridVertex_lt hr2 hc2) fun hEq => ?_
    have := gridVertex_inj hc1 hc2 hEq; rcases hne with h1 | h2 <;> omega
  -- Any cell `(row, col)` of `M_sq` NOT on cycle `1`
  -- (`1 ≤ row ≤ h ∧ 1 ≤ col ≤ h ∧ (row = 1 ∨ row = h ∨ col = 1 ∨ col = h)`) is disjoint from
  -- `L.verts`!
  have hnot_L : ∀ row col, row < l → col < l →
      ¬ (1 ≤ row ∧ row ≤ h ∧ 1 ≤ col ∧ col ≤ h ∧ (row = 1 ∨ row = h ∨ col = 1 ∨ col = h)) →
      ∀ v ∈ M_sq.branchSet (gridVertex l row col), v ∉ L.verts := by
    intro row col hr hc hnot v hv hvL
    obtain ⟨k, hk⟩ := L.verts_mem_iff.mp hvL
    have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    have hv_sq : v ∈ M_sq.branchSet (gridVertex l ((ringCoord h 0 k.1).1 + 1) ((ringCoord h 0 k.1).2 + 1)) := by
      rw [← hMh_eq _ (by omega) _ (by omega)]; exact L.seg_in_branch k v hk
    have hne : row ≠ (ringCoord h 0 k.1).1 + 1 ∨ col ≠ (ringCoord h 0 k.1).2 + 1 := by
      by_contra hEq; push Not at hEq
      apply hnot; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rcases hbd.2.2.2.2 with h1 | h2 | h3 | h4 <;> omega
    exact Set.disjoint_left.mp (hdisj_sq hr hc (by omega) (by omega) hne) hv hv_sq
  -- Peel `NM` to the `f_ctr`-side of `C_L`!
  obtain ⟨NM_p, e_p, f_p, hNMp, hχp, hep_lab, hep_t0, _, _, _, _, hfp_len, hfp_onC, hfp_distV, _, _⟩ :=
    NM.peel_to_cycle_side hNM hχ hCL_cyc (by omega) f_ctr
  -- Build a `SameFaceSide C_L`-chain lemma inside `M_sq` for cells avoiding cycle `1`:
  have hnot_onCL : ∀ z : Fin NM.F, ∀ v, v ∉ L.verts → NM.lab z = some v → ¬ NM.OnCycle C_L z := by
    intro z v hvL hzv ⟨c0, hc0, hse⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc0
    have h1 := hCL_lab ⟨i, by omega⟩
    have hiL : i < L.verts.length := hCL_len ▸ hi
    apply hvL
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · rw [hEq, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem hiL
    · rw [hEq, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
    · rw [hEq, (hNM.2.1 _).2, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem hiL
    · rw [hEq, hNM.1.t0_t2, (hNM.2.1 _).2, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
  have hsame_v : ∀ v, v ∉ L.verts → ∀ z₁ z₂ : Fin NM.F, NM.lab z₁ = some v → NM.lab z₂ = some v →
      NM.SameFaceSide C_L z₁ z₂ := by
    intro v hvL z₁ z₂ h1 h2
    have hv := Map.sameVertex_iff_eqvGen.mp (hNM.2.2 z₁ z₂ v h1 h2)
    have hwalk : ∀ {a b : Fin NM.F}, Relation.EqvGen NM.vStep a b → NM.lab a = some v → NM.SameFaceSide C_L a b := by
      intro a b hab; induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm a b hab ih => intro hb; exact (ih ((cw_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr hab)).trans hb)).symm
      | trans a m b h1' h2' ih1 ih2 =>
        intro ha; exact Relation.EqvGen.trans _ m _ (ih1 ha) (ih2 ((cw_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr h1')).symm.trans ha))
      | rel a b hab =>
        intro ha; rcases hab with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onCL a v hvL ha⟩)
    exact hwalk hv h1
  let kN : Fin (ringLen h 0) := ⟨c, by unfold ringLen; omega⟩
  let kE : Fin (ringLen h 0) := ⟨h - 1 + c, by unfold ringLen; omega⟩
  let kS : Fin (ringLen h 0) := ⟨2 * (h - 1) + c, by unfold ringLen; omega⟩
  let kW : Fin (ringLen h 0) := ⟨3 * (h - 1) + c, by unfold ringLen; omega⟩
  have hkN_rc : ringCoord h 0 kN.1 = (0, c) := by
    unfold ringCoord kN; dsimp only; split_ifs <;> (ext <;> omega)
  have hkE_rc : ringCoord h 0 kE.1 = (c, h - 1) := by
    unfold ringCoord kE; dsimp only; split_ifs <;> (ext <;> omega)
  have hkS_rc : ringCoord h 0 kS.1 = (h - 1, c) := by
    unfold ringCoord kS; dsimp only; split_ifs <;> (ext <;> omega)
  have hkW_rc : ringCoord h 0 kW.1 = (c, 0) := by
    unfold ringCoord kW; dsimp only; split_ifs <;> (ext <;> omega)
  have hseg_eq : ∀ k : Fin (ringLen h 0), ∀ v ∈ L.verts, v ∈ M_h.branchSet (ringVert h 0 k.1) → v ∈ L.seg k := by
    intro k v hvL hvbr
    obtain ⟨k', hk'⟩ := L.verts_mem_iff.mp hvL
    have hk_eq : k' = k := by
      by_contra hne
      have hrv_ne : ringVert h 0 k'.1 ≠ ringVert h 0 k.1 := fun hEq => hne (Fin.ext (ringVert_inj (by omega) k'.2 k.2 hEq))
      exact Set.disjoint_left.mp (hMh.2.2.2.2.1 _ (ringVert_lt (by omega) k'.2) _ (ringVert_lt (by omega) k.2) hrv_ne)
        (L.seg_in_branch k' v hk') hvbr
    exact hk_eq ▸ hk'
  -- Helper: given a cell `(r_in, c_in)` avoiding cycle `1` with a vertex `a_in` whose flag is on
  -- `f_ctr`-side,
  -- and an adjacent cycle-`1` cell `(r_bd, c_bd)` = `(ringCoord h 0 k) + (1, 1)`, produce a
  -- `Q`-walk from `a_in`
  -- to some `u_bd ∈ L.seg k` whose internal vertices all lie in `branch(r_in, c_in) ∪ branch(r_bd, c_bd)` and avoid `L.verts`,
  -- so every edge of the walk lifts to `NM_p.toMap.graph`!
  have hreach_seg : ∀ (r_in c_in : ℕ) (hr_in : r_in < l) (hc_in : c_in < l)
      (hnot_in : ¬ (1 ≤ r_in ∧ r_in ≤ h ∧ 1 ≤ c_in ∧ c_in ≤ h ∧ (r_in = 1 ∨ r_in = h ∨ c_in = 1 ∨ c_in = h)))
      (k : Fin (ringLen h 0)),
      let r_bd := (ringCoord h 0 k.1).1 + 1
      let c_bd := (ringCoord h 0 k.1).2 + 1
      (grid l l).adj.Adj (gridVertex l r_in c_in) (gridVertex l r_bd c_bd) →
      ∀ (a_in : ℕ) (ha_in : a_in ∈ M_sq.branchSet (gridVertex l r_in c_in))
        (fa : Fin NM.F), NM.lab fa = some a_in → (hfa_s : NM.SameFaceSide C_L f_ctr fa) →
      ∃ (u_bd : ℕ) (_ : u_bd ∈ L.seg k) (fb : Fin NM_p.F),
        NM_p.lab fb = some u_bd ∧
        ∃ (wk : NM_p.toMap.graph.Walk (Quot.mk NM_p.vStep (e_p ⟨fa, Or.inl hfa_s⟩)) (Quot.mk NM_p.vStep fb)),
          ∀ q ∈ wk.support, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = q ∧
            ∃ v, NM_p.lab z = some v ∧
              (v ∈ M_sq.branchSet (gridVertex l r_in c_in) ∨ v ∈ M_sq.branchSet (gridVertex l r_bd c_bd)) := by
    intro r_in c_in hr_in hc_in hnot_in k r_bd c_bd hadj_g a_in ha_in fa hfa hfa_side
    have hbd_rc := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    have hrbd_lt : r_bd < l := by dsimp [r_bd]; omega
    have hcbd_lt : c_bd < l := by dsimp [c_bd]; omega
    -- Helper: lift any `Q`-edge `(x, y)` inside `branch(r₁, c₁) × branch(r₂, c₂)` with `x ∉ L.verts` and `fx` on `f_ctr`-side
    -- into a 1-step `NM_p.toMap.graph.Adj`!
    have hstep_p : ∀ (r1 c1 r2 c2 : ℕ) (h1 : r1 < l) (h2 : c1 < l) (h3 : r2 < l) (h4 : c2 < l)
        (u v : ℕ) (hu : u ∈ M_sq.branchSet (gridVertex l r1 c1)) (hv : v ∈ M_sq.branchSet (gridVertex l r2 c2))
        (huv : Q.adj.Adj u v) (huL : u ∉ L.verts)
        (fu : Fin NM.F) (hfu : NM.lab fu = some u) (hfu_s : NM.SameFaceSide C_L f_ctr fu),
        ∃ (fz : Fin NM.F) (hfz_s : NM.SameFaceSide C_L f_ctr fz),
          NM.lab fz = some u ∧ NM.lab (NM.t0 fz) = some v ∧
          NM_p.toMap.graph.Adj (Quot.mk NM_p.vStep (e_p ⟨fu, Or.inl hfu_s⟩))
            (Quot.mk NM_p.vStep (e_p ⟨NM.t0 fz, Or.inl (Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))⟩)) := by
      intro r1 c1 r2 c2 h1 h2 h3 h4 u v hu hv huv huL fu hfu hfu_s
      obtain ⟨fz, hfzu, hfzv⟩ := hNM_sq r1 h1 c1 h2 r2 h3 c2 h4 u hu v hv huv
      have hfz_s : NM.SameFaceSide C_L f_ctr fz := Relation.EqvGen.trans _ fu _ hfu_s (hsame_v u huL fu fz hfu hfzu)
      have hfz_t0_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz) :=
        Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      have hsv_u : NM_p.SameVertex (e_p ⟨fu, Or.inl hfu_s⟩) (e_p ⟨fz, Or.inl hfz_s⟩) :=
        hNMp.2.2 _ _ u ((hep_lab _).trans hfu) ((hep_lab _).trans hfzu)
      have hne_q : Quot.mk NM_p.vStep (e_p ⟨fz, Or.inl hfz_s⟩) ≠ Quot.mk NM_p.vStep (e_p ⟨NM.t0 fz, Or.inl hfz_t0_s⟩) := fun hEq =>
        Q.adj.ne_of_adj huv (Option.some.inj (((hep_lab _).trans hfzu).symm.trans
          ((cw_lab_sv hNMp hEq).trans ((hep_lab _).trans hfzv))))
      have ht0_eq : NM_p.t0 (e_p ⟨fz, Or.inl hfz_s⟩) = e_p ⟨NM.t0 fz, Or.inl hfz_t0_s⟩ := by
        apply e_p.symm.injective; apply Subtype.ext
        rw [Equiv.symm_apply_apply]; exact hep_t0 ⟨fz, Or.inl hfz_s⟩
      refine ⟨fz, hfz_s, hfzu, hfzv, ?_⟩
      rw [show Quot.mk NM_p.vStep (e_p ⟨fu, Or.inl hfu_s⟩) = Quot.mk NM_p.vStep (e_p ⟨fz, Or.inl hfz_s⟩) from hsv_u]
      exact ⟨hne_q, e_p ⟨fz, Or.inl hfz_s⟩, Or.inl ⟨rfl, congrArg (Quot.mk NM_p.vStep) ht0_eq⟩⟩
    -- Step 1: Bridge from `branch(r_in, c_in)` to `branch(r_bd, c_bd)`.
    obtain ⟨b_in, hb_in, b_bd, hb_bd, hbbQ⟩ := hMsq_adj hadj_g
    obtain ⟨w1⟩ := (hMsq.2.2.2.1 _ (gridVertex_lt hr_in hc_in)).preconnected ⟨a_in, ha_in⟩ ⟨b_in, hb_in⟩
    -- Walk inside `branch(r_in, c_in)` from `a_in` to `b_in` (all avoid `L.verts`!).
    have hlift_in : ∀ {s t : {v // v ∈ M_sq.branchSet (gridVertex l r_in c_in)}}
        (q : (Q.adj.induce (M_sq.branchSet (gridVertex l r_in c_in))).Walk s t)
        (fs : Fin NM.F) (hfs : NM.lab fs = some s.1) (hfs_s : NM.SameFaceSide C_L f_ctr fs),
        ∃ (ft : Fin NM.F) (hft : NM.lab ft = some t.1) (hft_s : NM.SameFaceSide C_L f_ctr ft)
          (wk : NM_p.toMap.graph.Walk (Quot.mk NM_p.vStep (e_p ⟨fs, Or.inl hfs_s⟩)) (Quot.mk NM_p.vStep (e_p ⟨ft, Or.inl hft_s⟩))),
          ∀ x ∈ wk.support, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = x ∧
            ∃ v, NM_p.lab z = some v ∧ v ∈ M_sq.branchSet (gridVertex l r_in c_in) := by
      intro s t q; induction q with
      | @nil s =>
        intro fs hfs hfs_s
        exact ⟨fs, hfs, hfs_s, SimpleGraph.Walk.nil, fun x hx => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩⟩
      | @cons s s₁ t hss1 rest ih =>
        intro fs hfs hfs_s
        obtain ⟨fz, hfz_s, hfzu, hfzv, hadj_p⟩ := hstep_p r_in c_in r_in c_in hr_in hc_in hr_in hc_in
          s.1 s₁.1 s.2 s₁.2 hss1 (hnot_L r_in c_in hr_in hc_in hnot_in s.1 s.2) fs hfs hfs_s
        have hfz_t0_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz) :=
          Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        obtain ⟨ft, hft, hft_s, wk, hwk⟩ := ih (NM.t0 fz) hfzv hfz_t0_s
        refine ⟨ft, hft, hft_s, SimpleGraph.Walk.cons hadj_p wk, fun x hx => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩
        · exact hwk x hx'
    obtain ⟨f_bin, hf_bin, hf_bin_s, wk1, hwk1⟩ := hlift_in w1 fa hfa hfa_side
    obtain ⟨fz_br, hfz_br_s, hfz_u, hfz_v, hadj_br⟩ := hstep_p r_in c_in r_bd c_bd hr_in hc_in hrbd_lt hcbd_lt
      b_in b_bd hb_in hb_bd hbbQ (hnot_L r_in c_in hr_in hc_in hnot_in b_in hb_in) f_bin hf_bin hf_bin_s
    have hf_bbd_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz_br) :=
      Relation.EqvGen.trans _ fz_br _ hfz_br_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
    -- Step 2: Walk inside `branch(r_bd, c_bd)` from `b_bd` to the FIRST vertex hitting `L.verts` (which must be in `L.seg k`)!
    let u0 := (L.seg k).head (L.seg_ne k)
    have hu0_L : u0 ∈ L.verts := L.verts_mem_iff.mpr ⟨k, List.head_mem _⟩
    have hu0_br : u0 ∈ M_sq.branchSet (gridVertex l r_bd c_bd) := by
      rw [← hMh_eq (ringCoord h 0 k.1).1 (by omega) (ringCoord h 0 k.1).2 (by omega)]
      exact L.seg_in_branch k u0 (List.head_mem _)
    obtain ⟨w2⟩ := (hMsq.2.2.2.1 _ (gridVertex_lt hrbd_lt hcbd_lt)).preconnected ⟨b_bd, hb_bd⟩ ⟨u0, hu0_br⟩
    have hlift_bd : ∀ {s t : {v // v ∈ M_sq.branchSet (gridVertex l r_bd c_bd)}}
        (q : (Q.adj.induce (M_sq.branchSet (gridVertex l r_bd c_bd))).Walk s t)
        (fs : Fin NM.F) (hfs : NM.lab fs = some s.1) (hfs_s : NM.SameFaceSide C_L f_ctr fs),
        t.1 ∈ L.verts →
        ∃ (u_bd : ℕ) (_ : u_bd ∈ L.seg k) (fb : Fin NM_p.F),
          NM_p.lab fb = some u_bd ∧
          ∃ (wk : NM_p.toMap.graph.Walk (Quot.mk NM_p.vStep (e_p ⟨fs, Or.inl hfs_s⟩)) (Quot.mk NM_p.vStep fb)),
            ∀ x ∈ wk.support, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = x ∧
              ∃ v, NM_p.lab z = some v ∧ v ∈ M_sq.branchSet (gridVertex l r_bd c_bd) := by
      intro s t q; induction q with
      | @nil s =>
        intro fs hfs hfs_s hsL
        have hs_seg : s.1 ∈ L.seg k := hseg_eq k s.1 hsL (by
          change s.1 ∈ M_h.branchSet (gridVertex h (ringCoord h 0 k.1).1 (ringCoord h 0 k.1).2)
          rw [hMh_eq _ (by omega) _ (by omega)]; exact s.2)
        exact ⟨s.1, hs_seg, e_p ⟨fs, Or.inl hfs_s⟩, (hep_lab _).trans hfs, SimpleGraph.Walk.nil, fun x hx => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩⟩
      | @cons s s₁ t hss1 rest ih =>
        intro fs hfs hfs_s htL
        by_cases hsL : s.1 ∈ L.verts
        · have hs_seg : s.1 ∈ L.seg k := hseg_eq k s.1 hsL (by
            change s.1 ∈ M_h.branchSet (gridVertex h (ringCoord h 0 k.1).1 (ringCoord h 0 k.1).2)
            rw [hMh_eq _ (by omega) _ (by omega)]; exact s.2)
          exact ⟨s.1, hs_seg, e_p ⟨fs, Or.inl hfs_s⟩, (hep_lab _).trans hfs, SimpleGraph.Walk.nil, fun x hx => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            exact hx ▸ ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩⟩
        · obtain ⟨fz, hfz_s, hfzu, hfzv, hadj_p⟩ := hstep_p r_bd c_bd r_bd c_bd hrbd_lt hcbd_lt hrbd_lt hcbd_lt
            s.1 s₁.1 s.2 s₁.2 hss1 hsL fs hfs hfs_s
          have hfz_t0_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz) :=
            Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          obtain ⟨u_bd, hu_seg, fb, hfb, wk, hwk⟩ := ih (NM.t0 fz) hfzv hfz_t0_s htL
          refine ⟨u_bd, hu_seg, fb, hfb, SimpleGraph.Walk.cons hadj_p wk, fun x hx => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩
          · exact hwk x hx'
    obtain ⟨u_bd, hu_seg, fb, hfb, wk2, hwk2⟩ := hlift_bd w2 (NM.t0 fz_br) hfz_v hf_bbd_s hu0_L
    refine ⟨u_bd, hu_seg, fb, hfb, wk1.append (SimpleGraph.Walk.cons hadj_br wk2), fun x hx => ?_⟩
    rcases cw_mem_support_append _ _ hx with h1 | h2
    · obtain ⟨z, hz, v, hv, hv_in⟩ := hwk1 x h1
      exact ⟨z, hz, v, hv, Or.inl hv_in⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2'
      · exact ⟨e_p ⟨f_bin, Or.inl hf_bin_s⟩, rfl, b_in, (hep_lab _).trans hf_bin, Or.inl hb_in⟩
      · obtain ⟨z, hz, v, hv, hv_bd⟩ := hwk2 x h2'
        exact ⟨z, hz, v, hv, Or.inr hv_bd⟩
  -- Helper: walk across a chain of adjacent cells avoiding cycle `1` in `M_sq`!
  have hchain_walk : ∀ (P_cells : ℕ × ℕ → Prop)
      (hP_ok : ∀ r col, P_cells (r, col) → r < l ∧ col < l ∧
        ¬ (1 ≤ r ∧ r ≤ h ∧ 1 ≤ col ∧ col ≤ h ∧ (r = 1 ∨ r = h ∨ col = 1 ∨ col = h)))
      (cells : List (ℕ × ℕ)) (hne : cells ≠ [])
      (hcells_P : ∀ rc ∈ cells, P_cells rc)
      (hcells_adj : ∀ i (hi : i + 1 < cells.length),
        (grid l l).adj.Adj (gridVertex l (cells[i]'(by omega)).1 (cells[i]'(by omega)).2)
          (gridVertex l (cells[i + 1]'hi).1 (cells[i + 1]'hi).2))
      (a₀ : ℕ) (ha₀ : a₀ ∈ M_sq.branchSet (gridVertex l (cells.head hne).1 (cells.head hne).2))
      (fa₀ : Fin NM.F) (hfa₀ : NM.lab fa₀ = some a₀) (hfa₀_s : NM.SameFaceSide C_L f_ctr fa₀),
      ∃ (a₁ : ℕ) (ha₁ : a₁ ∈ M_sq.branchSet (gridVertex l (cells.getLast hne).1 (cells.getLast hne).2))
        (fa₁ : Fin NM.F) (hfa₁ : NM.lab fa₁ = some a₁) (hfa₁_s : NM.SameFaceSide C_L f_ctr fa₁)
        (wk : NM_p.toMap.graph.Walk (Quot.mk NM_p.vStep (e_p ⟨fa₀, Or.inl hfa₀_s⟩)) (Quot.mk NM_p.vStep (e_p ⟨fa₁, Or.inl hfa₁_s⟩))),
        ∀ x ∈ wk.support, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = x ∧
          ∃ v, NM_p.lab z = some v ∧ ∃ rc, P_cells rc ∧ v ∈ M_sq.branchSet (gridVertex l rc.1 rc.2) := by
    intro P_cells hP_ok cells
    induction cells with
    | nil => intro hne; exact absurd rfl hne
    | cons rc rest ih =>
      intro _ hcells_P hcells_adj a₀ ha₀ fa₀ hfa₀ hfa₀_s
      have hrc_P : P_cells rc := hcells_P rc (by simp)
      obtain ⟨hrc1, hrc2, hrc_not⟩ := hP_ok rc.1 rc.2 hrc_P
      cases rest with
      | nil =>
        exact ⟨a₀, ha₀, fa₀, hfa₀, hfa₀_s, SimpleGraph.Walk.nil, fun x hx => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ ⟨e_p ⟨fa₀, Or.inl hfa₀_s⟩, rfl, a₀, (hep_lab _).trans hfa₀, rc, hrc_P, ha₀⟩⟩
      | cons rc' rest' =>
        have hrc'_P : P_cells rc' := hcells_P rc' (by simp)
        obtain ⟨hrc'1, hrc'2, _⟩ := hP_ok rc'.1 rc'.2 hrc'_P
        have hadj0 : (grid l l).adj.Adj (gridVertex l rc.1 rc.2) (gridVertex l rc'.1 rc'.2) :=
          hcells_adj 0 (by simp)
        obtain ⟨b0, hb0, b1, hb1, hbbQ⟩ := hMsq_adj hadj0
        -- Walk inside `branch(rc)` from `a₀` to `b0`
        obtain ⟨w_in⟩ := (hMsq.2.2.2.1 _ (gridVertex_lt hrc1 hrc2)).preconnected ⟨a₀, ha₀⟩ ⟨b0, hb0⟩
        have hstep_cell : ∀ (r1 c1 r2 c2 : ℕ) (h1 : r1 < l) (h2 : c1 < l) (h3 : r2 < l) (h4 : c2 < l)
            (u v : ℕ) (hu : u ∈ M_sq.branchSet (gridVertex l r1 c1)) (hv : v ∈ M_sq.branchSet (gridVertex l r2 c2))
            (huv : Q.adj.Adj u v) (huL : u ∉ L.verts)
            (fu : Fin NM.F) (hfu : NM.lab fu = some u) (hfu_s : NM.SameFaceSide C_L f_ctr fu),
            ∃ (fz : Fin NM.F) (hfz_s : NM.SameFaceSide C_L f_ctr fz),
              NM.lab fz = some u ∧ NM.lab (NM.t0 fz) = some v ∧
              NM_p.toMap.graph.Adj (Quot.mk NM_p.vStep (e_p ⟨fu, Or.inl hfu_s⟩))
                (Quot.mk NM_p.vStep (e_p ⟨NM.t0 fz, Or.inl (Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))⟩)) := by
          intro r1 c1 r2 c2 h1 h2 h3 h4 u v hu hv huv huL fu hfu hfu_s
          obtain ⟨fz, hfzu, hfzv⟩ := hNM_sq r1 h1 c1 h2 r2 h3 c2 h4 u hu v hv huv
          have hfz_s : NM.SameFaceSide C_L f_ctr fz := Relation.EqvGen.trans _ fu _ hfu_s (hsame_v u huL fu fz hfu hfzu)
          have hfz_t0_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz) :=
            Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          have hsv_u : NM_p.SameVertex (e_p ⟨fu, Or.inl hfu_s⟩) (e_p ⟨fz, Or.inl hfz_s⟩) :=
            hNMp.2.2 _ _ u ((hep_lab _).trans hfu) ((hep_lab _).trans hfzu)
          have hne_q : Quot.mk NM_p.vStep (e_p ⟨fz, Or.inl hfz_s⟩) ≠ Quot.mk NM_p.vStep (e_p ⟨NM.t0 fz, Or.inl hfz_t0_s⟩) := fun hEq =>
            Q.adj.ne_of_adj huv (Option.some.inj (((hep_lab _).trans hfzu).symm.trans
              ((cw_lab_sv hNMp hEq).trans ((hep_lab _).trans hfzv))))
          have ht0_eq : NM_p.t0 (e_p ⟨fz, Or.inl hfz_s⟩) = e_p ⟨NM.t0 fz, Or.inl hfz_t0_s⟩ := by
            apply e_p.symm.injective; apply Subtype.ext
            rw [Equiv.symm_apply_apply]; exact hep_t0 ⟨fz, Or.inl hfz_s⟩
          refine ⟨fz, hfz_s, hfzu, hfzv, ?_⟩
          rw [show Quot.mk NM_p.vStep (e_p ⟨fu, Or.inl hfu_s⟩) = Quot.mk NM_p.vStep (e_p ⟨fz, Or.inl hfz_s⟩) from hsv_u]
          exact ⟨hne_q, e_p ⟨fz, Or.inl hfz_s⟩, Or.inl ⟨rfl, congrArg (Quot.mk NM_p.vStep) ht0_eq⟩⟩
        have hlift_cell : ∀ {s t : {v // v ∈ M_sq.branchSet (gridVertex l rc.1 rc.2)}}
            (q : (Q.adj.induce (M_sq.branchSet (gridVertex l rc.1 rc.2))).Walk s t)
            (fs : Fin NM.F) (hfs : NM.lab fs = some s.1) (hfs_s : NM.SameFaceSide C_L f_ctr fs),
            ∃ (ft : Fin NM.F) (hft : NM.lab ft = some t.1) (hft_s : NM.SameFaceSide C_L f_ctr ft)
              (wk : NM_p.toMap.graph.Walk (Quot.mk NM_p.vStep (e_p ⟨fs, Or.inl hfs_s⟩)) (Quot.mk NM_p.vStep (e_p ⟨ft, Or.inl hft_s⟩))),
              ∀ x ∈ wk.support, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = x ∧
                ∃ v, NM_p.lab z = some v ∧ v ∈ M_sq.branchSet (gridVertex l rc.1 rc.2) := by
          intro s t q; induction q with
          | @nil s =>
            intro fs hfs hfs_s
            exact ⟨fs, hfs, hfs_s, SimpleGraph.Walk.nil, fun x hx => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              exact hx ▸ ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩⟩
          | @cons s s₁ t hss1 rest_w ih_w =>
            intro fs hfs hfs_s
            obtain ⟨fz, hfz_s, _, hfzv, hadj_p⟩ := hstep_cell rc.1 rc.2 rc.1 rc.2 hrc1 hrc2 hrc1 hrc2
              s.1 s₁.1 s.2 s₁.2 hss1 (hnot_L rc.1 rc.2 hrc1 hrc2 hrc_not s.1 s.2) fs hfs hfs_s
            have hfz_t0_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz) :=
              Relation.EqvGen.trans _ fz _ hfz_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
            obtain ⟨ft, hft, hft_s, wk, hwk⟩ := ih_w (NM.t0 fz) hfzv hfz_t0_s
            refine ⟨ft, hft, hft_s, SimpleGraph.Walk.cons hadj_p wk, fun x hx => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact ⟨e_p ⟨fs, Or.inl hfs_s⟩, rfl, s.1, (hep_lab _).trans hfs, s.2⟩
            · exact hwk x hx'
        obtain ⟨fb0, hfb0, hfb0_s, wk_c, hwk_c⟩ := hlift_cell w_in fa₀ hfa₀ hfa₀_s
        obtain ⟨fz_e, hfz_e_s, _, hfz_b1, hadj_e⟩ := hstep_cell rc.1 rc.2 rc'.1 rc'.2 hrc1 hrc2 hrc'1 hrc'2
          b0 b1 hb0 hb1 hbbQ (hnot_L rc.1 rc.2 hrc1 hrc2 hrc_not b0 hb0) fb0 hfb0 hfb0_s
        have hfb1_s : NM.SameFaceSide C_L f_ctr (NM.t0 fz_e) :=
          Relation.EqvGen.trans _ fz_e _ hfz_e_s (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
        obtain ⟨a₁, ha₁, fa₁, hfa₁, hfa₁_s, wk_rest, hwk_rest⟩ :=
          ih (List.cons_ne_nil _ _) (fun x hx => hcells_P x (List.mem_cons_of_mem _ hx))
            (fun i hi => hcells_adj (i + 1) (by simpa using hi))
            b1 hb1 (NM.t0 fz_e) hfz_b1 hfb1_s
        refine ⟨a₁, ha₁, fa₁, hfa₁, hfa₁_s, wk_c.append (SimpleGraph.Walk.cons hadj_e wk_rest), fun x hx => ?_⟩
        rcases cw_mem_support_append _ _ hx with h1 | h2
        · obtain ⟨z, hz, v, hv, hv_rc⟩ := hwk_c x h1
          exact ⟨z, hz, v, hv, rc, hrc_P, hv_rc⟩
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact ⟨e_p ⟨fb0, Or.inl hfb0_s⟩, rfl, b0, (hep_lab _).trans hfb0, rc, hrc_P, hb0⟩
          · exact hwk_rest x h2'
  -- Now build Walk 1 (North-South interior walk through centre `(c+1, c+1)`) and Walk 2 (East-West top-frame walk through `(0, c+1)`)!
  let P_in : ℕ × ℕ → Prop := fun rc => 2 ≤ rc.1 ∧ rc.1 ≤ h - 1 ∧ rc.2 = c + 1
  let P_fr : ℕ × ℕ → Prop := fun rc => rc.1 < l ∧ rc.2 < l ∧ (rc.1 = 0 ∨ rc.2 = 0 ∨ rc.2 = h + 1)
  have hPin_ok : ∀ r col, P_in (r, col) → r < l ∧ col < l ∧
      ¬ (1 ≤ r ∧ r ≤ h ∧ 1 ≤ col ∧ col ≤ h ∧ (r = 1 ∨ r = h ∨ col = 1 ∨ col = h)) := by
    intro r col ⟨h1, h2, h3⟩; refine ⟨by omega, by omega, ?_⟩
    rintro ⟨_, _, _, _, h4 | h4 | h4 | h4⟩ <;> omega
  have hPfr_ok : ∀ r col, P_fr (r, col) → r < l ∧ col < l ∧
      ¬ (1 ≤ r ∧ r ≤ h ∧ 1 ≤ col ∧ col ≤ h ∧ (r = 1 ∨ r = h ∨ col = 1 ∨ col = h)) := by
    intro r col ⟨h1, h2, h3⟩; refine ⟨h1, h2, ?_⟩
    rintro ⟨ha, hb, hc, hd, _⟩; rcases h3 with h3 | h3 | h3 <;> omega
  -- Walk 1a: centre `(c+1, c+1)` up to `(2, c+1)`, then into `L.seg kN` at `(1, c+1)`!
  let upCells : List (ℕ × ℕ) := List.ofFn fun i : Fin c => (c + 1 - i.1, c + 1)
  have hup_ne : upCells ≠ [] := by intro h0; have := congrArg List.length h0; simp [upCells] at this; omega
  have hup_head : upCells.head hup_ne = (c + 1, c + 1) := by
    simp [upCells, List.head_eq_getElem_zero]
  have hup_last : upCells.getLast hup_ne = (2, c + 1) := by
    rw [List.getLast_eq_getElem]; simp [upCells]; omega
  obtain ⟨a_top, ha_top, f_top, hf_top, hf_top_s, wk_up, hwk_up⟩ :=
    hchain_walk P_in hPin_ok upCells hup_ne
      (fun rc hrc => by simp only [upCells, List.mem_ofFn] at hrc; obtain ⟨i, rfl⟩ := hrc; exact ⟨by omega, by omega, rfl⟩)
      (fun i hi => by
        simp only [upCells, List.length_ofFn, List.getElem_ofFn] at hi ⊢
        rw [show c + 1 - i = (c + 1 - (i + 1)) + 1 by omega]
        exact (grid_adj_vert (by omega) (by omega)).symm)
      u_ctr (by rw [hup_head]; exact hu_ctr) f_ctr hf_ctr (Relation.EqvGen.refl _)
  rw [hup_last] at ha_top
  obtain ⟨uN, huN_seg, fN, hfN, wk_N, hwk_N⟩ :=
    hreach_seg 2 (c + 1) (by omega) (by omega) (hPin_ok 2 (c + 1) ⟨le_rfl, by omega, rfl⟩).2.2 kN
      (by simp only [hkN_rc]; exact (grid_adj_vert (by omega) (by omega)).symm)
      a_top ha_top f_top hf_top hf_top_s
  -- Walk 1b: centre `(c+1, c+1)` down to `(h - 1, c+1)`, then into `L.seg kS` at `(h, c+1)`!
  let dnCells : List (ℕ × ℕ) := List.ofFn fun i : Fin c => (c + 1 + i.1, c + 1)
  have hdn_ne : dnCells ≠ [] := by intro h0; have := congrArg List.length h0; simp [dnCells] at this; omega
  have hdn_head : dnCells.head hdn_ne = (c + 1, c + 1) := by simp [dnCells, List.head_eq_getElem_zero]
  have hdn_last : dnCells.getLast hdn_ne = (h - 1, c + 1) := by
    rw [List.getLast_eq_getElem]; simp [dnCells]; omega
  obtain ⟨a_bot, ha_bot, f_bot, hf_bot, hf_bot_s, wk_dn, hwk_dn⟩ :=
    hchain_walk P_in hPin_ok dnCells hdn_ne
      (fun rc hrc => by simp only [dnCells, List.mem_ofFn] at hrc; obtain ⟨i, rfl⟩ := hrc; exact ⟨by omega, by omega, rfl⟩)
      (fun i hi => by
        simp only [dnCells, List.length_ofFn, List.getElem_ofFn] at hi ⊢
        rw [show c + 1 + (i + 1) = (c + 1 + i) + 1 by omega]
        exact grid_adj_vert (by omega) (by omega))
      u_ctr (by rw [hdn_head]; exact hu_ctr) f_ctr hf_ctr (Relation.EqvGen.refl _)
  rw [hdn_last] at ha_bot
  obtain ⟨uS, huS_seg, fS, hfS, wk_S, hwk_S⟩ :=
    hreach_seg (h - 1) (c + 1) (by omega) (by omega) (hPin_ok (h - 1) (c + 1) ⟨by omega, le_rfl, rfl⟩).2.2 kS
      (by simp only [hkS_rc]; exact grid_adj_vert (r := l) (c := l) (by omega) (by omega))
      a_bot ha_bot f_bot hf_bot hf_bot_s
  -- Walk 2a: top frame `(0, c+1)` right to `(0, h+1)` then down to `(c+1, h+1)`, then into `L.seg kE` at `(c+1, h)`!
  let rightCells : List (ℕ × ℕ) :=
    (List.ofFn fun i : Fin (c + 2) => (0, c + 1 + i.1)) ++
    (List.ofFn fun i : Fin (c + 1) => (i.1 + 1, h + 1))
  have hr_ne : rightCells ≠ [] := by intro h0; have := congrArg List.length h0; simp [rightCells] at this
  have hr_head : rightCells.head hr_ne = (0, c + 1) := by simp [rightCells, List.head_eq_getElem_zero]
  have hr_last : rightCells.getLast hr_ne = (c + 1, h + 1) := by
    rw [List.getLast_append_of_ne_nil _ (by intro h0; have := congrArg List.length h0; simp at this)]
    rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]; ext <;> omega
  obtain ⟨a_E, ha_E, f_E, hf_E, hf_E_s, wk_R, hwk_R⟩ :=
    hchain_walk P_fr hPfr_ok rightCells hr_ne
      (fun rc hrc => by
        simp only [rightCells, List.mem_append, List.mem_ofFn] at hrc
        rcases hrc with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨by omega, by omega, Or.inl rfl⟩
        · exact ⟨by omega, by omega, Or.inr (Or.inr rfl)⟩)
      (fun i hi => by
        simp only [rightCells, List.length_append, List.length_ofFn] at hi
        by_cases h1 : i + 1 < c + 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn, show c + 1 + (i + 1) = (c + 1 + i) + 1 by omega]
          exact grid_adj_horiz (r := l) (c := l) (by omega) (by omega)
        · by_cases h2 : i < c + 2
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn, show i = c + 1 by omega,
              show c + 1 + (c + 1) = h + 1 by omega, show c + 1 + 1 - (c + 2) = 0 by omega]
            exact grid_adj_vert (r := l) (c := l) (by omega) (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn,
              show i + 1 - (c + 2) + 1 = (i - (c + 2) + 1) + 1 by omega]
            exact grid_adj_vert (r := l) (c := l) (by omega) (by omega))
      u_fr (by rw [hr_head]; exact hu_fr) f_fr hf_fr hSame.symm
  rw [hr_last] at ha_E
  obtain ⟨uE, huE_seg, fE, hfE, wk_E, hwk_E⟩ :=
    hreach_seg (c + 1) (h + 1) (by omega) (by omega) (hPfr_ok (c + 1) (h + 1) ⟨by omega, by omega, Or.inr (Or.inr rfl)⟩).2.2 kE
      (by simp only [hkE_rc, show h - 1 + 1 = h by omega]; exact (grid_adj_horiz (r := l) (c := l) (by omega) (by omega)).symm)
      a_E ha_E f_E hf_E hf_E_s
  -- Walk 2b: top frame `(0, c+1)` left to `(0, 0)` then down to `(c+1, 0)`, then into `L.seg kW` at `(c+1, 1)`!
  let leftCells : List (ℕ × ℕ) :=
    (List.ofFn fun i : Fin (c + 2) => (0, c + 1 - i.1)) ++
    (List.ofFn fun i : Fin (c + 1) => (i.1 + 1, 0))
  have hl_ne : leftCells ≠ [] := by intro h0; have := congrArg List.length h0; simp [leftCells] at this
  have hl_head : leftCells.head hl_ne = (0, c + 1) := by simp [leftCells, List.head_eq_getElem_zero]
  have hl_last : leftCells.getLast hl_ne = (c + 1, 0) := by
    rw [List.getLast_append_of_ne_nil _ (by intro h0; have := congrArg List.length h0; simp at this)]
    rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]; ext <;> omega
  obtain ⟨a_W, ha_W, f_W, hf_W, hf_W_s, wk_L, hwk_L⟩ :=
    hchain_walk P_fr hPfr_ok leftCells hl_ne
      (fun rc hrc => by
        simp only [leftCells, List.mem_append, List.mem_ofFn] at hrc
        rcases hrc with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨by omega, by omega, Or.inl rfl⟩
        · exact ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩)
      (fun i hi => by
        simp only [leftCells, List.length_append, List.length_ofFn] at hi
        by_cases h1 : i + 1 < c + 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn, show c + 1 - i = (c + 1 - (i + 1)) + 1 by omega]
          exact (grid_adj_horiz (r := l) (c := l) (by omega) (by omega)).symm
        · by_cases h2 : i < c + 2
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn, show i = c + 1 by omega,
              show c + 1 - (c + 1) = 0 by omega, show c + 1 + 1 - (c + 2) = 0 by omega]
            exact grid_adj_vert (r := l) (c := l) (by omega) (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn, List.length_ofFn,
              show i + 1 - (c + 2) + 1 = (i - (c + 2) + 1) + 1 by omega]
            exact grid_adj_vert (r := l) (c := l) (by omega) (by omega))
      u_fr (by rw [hl_head]; exact hu_fr) f_fr hf_fr hSame.symm
  rw [hl_last] at ha_W
  obtain ⟨uW, huW_seg, fW, hfW, wk_W, hwk_W⟩ :=
    hreach_seg (c + 1) 0 (by omega) (by omega) (hPfr_ok (c + 1) 0 ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩).2.2 kW
      (by simp only [hkW_rc, Nat.zero_add]; exact grid_adj_horiz (by omega) (by omega))
      a_W ha_W f_W hf_W hf_W_s
  -- Combine into two connected disjoint sets `K₁` (North-South walk) and `K₂` (East-West walk) in `NM_p.toMap.graph`!
  let wk_NS := (wk_up.append wk_N).reverse.append (wk_dn.append wk_S)
  let wk_EW := (wk_R.append wk_E).reverse.append (wk_L.append wk_W)
  let K₁ : Set (Quot NM_p.vStep) := {q | q ∈ wk_NS.support}
  let K₂ : Set (Quot NM_p.vStep) := {q | q ∈ wk_EW.support}
  have hK1_cells : ∀ q ∈ K₁, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = q ∧
      ∃ v, NM_p.lab z = some v ∧ ∃ rc, (P_in rc ∨ rc = (1, c + 1) ∨ rc = (h, c + 1)) ∧ v ∈ M_sq.branchSet (gridVertex l rc.1 rc.2) := by
    intro q hq
    rcases cw_mem_support_append _ _ hq with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      rcases cw_mem_support_append _ _ h1 with h1a | h1b
      · obtain ⟨z, hz, v, hv, rc, hrc, hv_br⟩ := hwk_up q h1a
        exact ⟨z, hz, v, hv, rc, Or.inl hrc, hv_br⟩
      · obtain ⟨z, hz, v, hv, h12⟩ := hwk_N q h1b
        rcases h12 with h12 | h12
        · exact ⟨z, hz, v, hv, (2, c + 1), Or.inl ⟨le_rfl, by omega, rfl⟩, h12⟩
        · exact ⟨z, hz, v, hv, (1, c + 1), Or.inr (Or.inl rfl), by simpa only [hkN_rc] using h12⟩
    · rcases cw_mem_support_append _ _ h2 with h2a | h2b
      · obtain ⟨z, hz, v, hv, rc, hrc, hv_br⟩ := hwk_dn q h2a
        exact ⟨z, hz, v, hv, rc, Or.inl hrc, hv_br⟩
      · obtain ⟨z, hz, v, hv, h12⟩ := hwk_S q h2b
        rcases h12 with h12 | h12
        · exact ⟨z, hz, v, hv, (h - 1, c + 1), Or.inl ⟨by omega, le_rfl, rfl⟩, h12⟩
        · exact ⟨z, hz, v, hv, (h, c + 1), Or.inr (Or.inr rfl), by simpa only [hkS_rc, show h - 1 + 1 = h by omega] using h12⟩
  have hK2_cells : ∀ q ∈ K₂, ∃ z : Fin NM_p.F, Quot.mk NM_p.vStep z = q ∧
      ∃ v, NM_p.lab z = some v ∧ ∃ rc, (P_fr rc ∨ rc = (c + 1, h) ∨ rc = (c + 1, 1)) ∧ v ∈ M_sq.branchSet (gridVertex l rc.1 rc.2) := by
    intro q hq
    rcases cw_mem_support_append _ _ hq with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      rcases cw_mem_support_append _ _ h1 with h1a | h1b
      · obtain ⟨z, hz, v, hv, rc, hrc, hv_br⟩ := hwk_R q h1a
        exact ⟨z, hz, v, hv, rc, Or.inl hrc, hv_br⟩
      · obtain ⟨z, hz, v, hv, h12⟩ := hwk_E q h1b
        rcases h12 with h12 | h12
        · exact ⟨z, hz, v, hv, (c + 1, h + 1), Or.inl ⟨by omega, by omega, Or.inr (Or.inr rfl)⟩, h12⟩
        · exact ⟨z, hz, v, hv, (c + 1, h), Or.inr (Or.inl rfl), by simpa only [hkE_rc, show h - 1 + 1 = h by omega] using h12⟩
    · rcases cw_mem_support_append _ _ h2 with h2a | h2b
      · obtain ⟨z, hz, v, hv, rc, hrc, hv_br⟩ := hwk_L q h2a
        exact ⟨z, hz, v, hv, rc, Or.inl hrc, hv_br⟩
      · obtain ⟨z, hz, v, hv, h12⟩ := hwk_W q h2b
        rcases h12 with h12 | h12
        · exact ⟨z, hz, v, hv, (c + 1, 0), Or.inl ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩, h12⟩
        · exact ⟨z, hz, v, hv, (c + 1, 1), Or.inr (Or.inr rfl), by simpa only [hkW_rc, Nat.zero_add] using h12⟩
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro q h1 h2
    obtain ⟨z1, rfl, v1, hv1, rc1, hrc1, hv1_br⟩ := hK1_cells q h1
    obtain ⟨z2, hq, v2, hv2, rc2, hrc2, hv2_br⟩ := hK2_cells (Quot.mk NM_p.vStep z1) h2
    have hv_eq : v1 = v2 := Option.some.inj (hv1.symm.trans ((cw_lab_sv hNMp hq.symm).trans hv2))
    have hbd1 : rc1.1 < l ∧ rc1.2 < l := by
      rcases hrc1 with ⟨_, _, _⟩ | rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hbd2 : rc2.1 < l ∧ rc2.2 < l := by
      rcases hrc2 with ⟨h1', h2', _⟩ | rfl | rfl; exact ⟨h1', h2'⟩; exact ⟨by omega, by omega⟩; exact ⟨by omega, by omega⟩
    have hne : rc1.1 ≠ rc2.1 ∨ rc1.2 ≠ rc2.2 := by
      rcases hrc1 with ⟨a1, a2, a3⟩ | rfl | rfl <;> rcases hrc2 with ⟨b1, b2, b3 | b3 | b3⟩ | rfl | rfl <;> omega
    exact Set.disjoint_left.mp (hdisj_sq hbd1.1 hbd1.2 hbd2.1 hbd2.2 hne) hv1_br (hv_eq ▸ hv2_br)
  have hwalk_conn : ∀ {u v : Quot NM_p.vStep} (wk : NM_p.toMap.graph.Walk u v),
      ∀ a ∈ ({q | q ∈ wk.support} : Set (Quot NM_p.vStep)),
      ∀ b ∈ ({q | q ∈ wk.support} : Set (Quot NM_p.vStep)),
        ∃ w : NM_p.toMap.graph.Walk a b, ∀ z ∈ w.support, z ∈ wk.support := by
    intro u v wk a ha b hb
    have hto : ∀ c ∈ wk.support, ∃ w : NM_p.toMap.graph.Walk u c, ∀ z ∈ w.support, z ∈ wk.support := fun c hc =>
      ⟨wk.takeUntil c hc, fun z hz => SimpleGraph.Walk.support_takeUntil_subset_support wk hc hz⟩
    obtain ⟨wa, hwa⟩ := hto a ha
    obtain ⟨wb, hwb⟩ := hto b hb
    refine ⟨wa.reverse.append wb, fun z hz => ?_⟩
    rcases cw_mem_support_append _ _ hz with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hwa z h1
    · exact hwb z h2
  -- Read the boundary list `ω` around `f_p` and contradict `NodeMap.no_alternating_contacts_crosses`!
  have honC_lab : ∀ z : Fin NM.F, NM.OnCycle C_L z → ∃ w ∈ L.verts, NM.lab z = some w := by
    rintro z ⟨c_f, hc_f, hse⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have h1 := hCL_lab ⟨j, by omega⟩
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · exact ⟨L.verts[j]'(by omega), List.getElem_mem _, hEq ▸ h1.1⟩
    · exact ⟨L.verts[(j + 1) % L.verts.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _, hEq ▸ h1.2⟩
    · exact ⟨L.verts[j]'(by omega), List.getElem_mem _,
        hEq ▸ (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans h1.1⟩
    · exact ⟨L.verts[(j + 1) % L.verts.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _,
        by rw [hEq, hNM.1.t0_t2]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans h1.2⟩
  let ω : List ℕ := List.ofFn fun k : Fin L.verts.length => (NM_p.lab (NM_p.faceStep^[k.1] f_p)).getD 0
  have hω_len : ω.length = L.verts.length := List.length_ofFn
  have hω_lab : ∀ k : Fin L.verts.length, NM_p.lab (NM_p.faceStep^[k.1] f_p) = some (ω[k.1]'(by omega)) ∧
      ω[k.1]'(by omega) ∈ L.verts := by
    intro k
    have hon := hfp_onC ⟨k.1, by omega⟩
    obtain ⟨w, hwL, hlabw⟩ := honC_lab _ hon
    have hlab' : NM_p.lab (NM_p.faceStep^[k.1] f_p) = some w := by
      have := hep_lab (e_p.symm (NM_p.faceStep^[k.1] f_p))
      simpa using this.trans hlabw
    have hget : ω[k.1]'(by omega) = w := by simp [ω, hlab']
    exact ⟨hget ▸ hlab', hget ▸ hwL⟩
  have hω_nd : ω.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    have hi := (hω_lab ⟨i.1, by omega⟩).1
    have hj := (hω_lab ⟨j.1, by omega⟩).1
    have hEq' : NM_p.lab (NM_p.faceStep^[i.1] f_p) = NM_p.lab (NM_p.faceStep^[j.1] f_p) := by
      rw [hi, hj]; congr 1
    have hsv := hNMp.2.2 _ _ _ hi (hEq'.symm.trans hi)
    by_contra hne
    let i' : Fin C_L.length := ⟨i.1, by omega⟩
    let j' : Fin C_L.length := ⟨j.1, by omega⟩
    have hne_fin : i' ≠ j' := fun h => hne (Fin.ext (congrArg (Fin.val : Fin C_L.length → ℕ) h))
    exact hfp_distV i' j' hne_fin hsv
  have hω_mem : ∀ x ∈ ω, x ∈ L.verts := by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hω_lab ⟨k, by omega⟩).2
  have hω_step : ∀ i : Fin ω.length,
      let a := L.verts.idxOf ω[i]
      let b := L.verts.idxOf (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)))
      b = (a + 1) % L.verts.length ∨ a = (b + 1) % L.verts.length := by
    intro i
    let zi := NM_p.faceStep^[i.1] f_p
    let znext := NM_p.faceStep^[(i.1 + 1) % ω.length] f_p
    have hstep_eq : NM_p.faceStep zi = znext := by
      dsimp only [zi, znext]
      by_cases hlt : i.1 + 1 < ω.length
      · rw [Nat.mod_eq_of_lt hlt]; exact (Function.iterate_succ_apply' NM_p.faceStep i.1 f_p).symm
      · have hEq : i.1 + 1 = ω.length := by omega
        have hEq_fl : i.1.succ = NM_p.faceLength f_p := by omega
        rw [hEq, Nat.mod_self]
        change NM_p.faceStep (NM_p.faceStep^[i.1] f_p) = f_p
        rw [← Function.iterate_succ_apply' NM_p.faceStep i.1 f_p, hEq_fl]
        exact NM_p.toMap.faceStep_iterate_faceLength f_p
    have hlab_zi : NM_p.lab zi = some ω[i] := (hω_lab ⟨i.1, by omega⟩).1
    have hlab_t0zi : NM_p.lab (NM_p.t0 zi) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      have hsv : NM_p.SameVertex (NM_p.t0 zi) znext := by
        rw [← hstep_eq]; exact NM_p.sameVertex_t1 (NM_p.t0 zi)
      exact (cw_lab_sv hNMp hsv).trans
        (hω_lab ⟨(i.1 + 1) % ω.length, by have := Nat.mod_lt (i.1 + 1) (Fin.pos i); omega⟩).1
    let w := (e_p.symm zi).1
    have hlab_w : NM.lab w = some ω[i] := by
      have h1 : NM_p.lab zi = NM.lab w := by simpa [w] using hep_lab (e_p.symm zi)
      exact h1.symm.trans hlab_zi
    have hlab_t0w : NM.lab (NM.t0 w) = some (ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      have ht0_e : NM.t0 w = (e_p.symm (NM_p.t0 zi)).1 := by simpa [w] using (hep_t0 (e_p.symm zi)).symm
      rw [ht0_e]
      have h1 : NM_p.lab (NM_p.t0 zi) = NM.lab (e_p.symm (NM_p.t0 zi)).1 := by simpa using hep_lab (e_p.symm (NM_p.t0 zi))
      exact h1.symm.trans hlab_t0zi
    obtain ⟨c_f, hc_f, hse⟩ := hfp_onC ⟨i.1, by omega⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have hjL : j < L.verts.length := by omega
    have hjn : (j + 1) % L.verts.length < L.verts.length := Nat.mod_lt _ (by omega)
    have hlj : NM.lab (C_L[j]'hj) = some L.verts[j] := (hCL_lab ⟨j, hjL⟩).1
    have hljn : NM.lab (NM.t0 (C_L[j]'hj)) = some L.verts[(j + 1) % L.verts.length] := (hCL_lab ⟨j, hjL⟩).2
    have hidx_j : L.verts.idxOf L.verts[j] = j := List.Nodup.idxOf_getElem hL_nd j hjL
    have hidx_jn : L.verts.idxOf L.verts[(j + 1) % L.verts.length] = (j + 1) % L.verts.length :=
      List.Nodup.idxOf_getElem hL_nd _ hjn
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · have hEq' : w = C_L[j]'hj := hEq
      have ha : ω[i] = L.verts[j] := Option.some.inj (hlab_w.symm.trans (hEq' ▸ hlj))
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = L.verts[(j + 1) % L.verts.length] :=
        Option.some.inj (hlab_t0w.symm.trans (hEq' ▸ hljn))
      left; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t0 (C_L[j]'hj) := hEq
      have ha : ω[i] = L.verts[(j + 1) % L.verts.length] := Option.some.inj (hlab_w.symm.trans (hEq' ▸ hljn))
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = L.verts[j] :=
        Option.some.inj (hlab_t0w.symm.trans (by rw [hEq', hNM.1.t0_t0]; exact hlj))
      right; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t2 (C_L[j]'hj) := hEq
      have ha : ω[i] = L.verts[j] := Option.some.inj (hlab_w.symm.trans
        (by rw [hEq']; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hlj))
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = L.verts[(j + 1) % L.verts.length] :=
        Option.some.inj (hlab_t0w.symm.trans
          (by rw [hEq', hNM.1.t0_t2]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hljn))
      left; rw [ha, hb, hidx_j, hidx_jn]
    · have hEq' : w = NM.t0 (NM.t2 (C_L[j]'hj)) := hEq
      have ha : ω[i] = L.verts[(j + 1) % L.verts.length] := Option.some.inj (hlab_w.symm.trans
        (by rw [hEq', hNM.1.t0_t2]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hljn))
      have hb : ω[(i.1 + 1) % ω.length]'(Nat.mod_lt _ (Fin.pos i)) = L.verts[j] :=
        Option.some.inj (hlab_t0w.symm.trans
          (by rw [hEq', hNM.1.t0_t0]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hlj))
      right; rw [ha, hb, hidx_j, hidx_jn]
  have huN_L : uN ∈ L.verts := L.verts_mem_iff.mpr ⟨kN, huN_seg⟩
  have huE_L : uE ∈ L.verts := L.verts_mem_iff.mpr ⟨kE, huE_seg⟩
  have huS_L : uS ∈ L.verts := L.verts_mem_iff.mpr ⟨kS, huS_seg⟩
  have huW_L : uW ∈ L.verts := L.verts_mem_iff.mpr ⟨kW, huW_seg⟩
  have hcross_L : Crosses L.verts uN uS uE uW := by
    have hlt1 : kN.1 < kE.1 := by dsimp [kN, kE]; omega
    have hlt2 : kE.1 < kS.1 := by dsimp [kE, kS]; omega
    have hlt3 : kS.1 < kW.1 := by dsimp [kS, kW]; omega
    exact L.crosses_of_four_segs (by omega) hMh hlt1 hlt2 hlt3 huN_seg huE_seg huS_seg huW_seg
  have hcross_ω : Crosses ω uN uS uE uW :=
    cw_crosses_of_cycle_reindexing (by omega) hω_len hω_nd hL_nd hω_mem hω_step huN_L huS_L huE_L huW_L hcross_L
  have hv_mem_ω : ∀ x ∈ L.verts, x ∈ ω := by
    have hsub : ω.toFinset ⊆ L.verts.toFinset := fun x hx => List.mem_toFinset.mpr (hω_mem x (List.mem_toFinset.mp hx))
    have hcard : ω.toFinset.card = L.verts.toFinset.card := by
      rw [List.toFinset_card_of_nodup hω_nd, List.toFinset_card_of_nodup hL_nd, hω_len]
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x hx; exact List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hx)
  have hApp : NM_p.AppearsAround f_p ω :=
    ⟨f_p, NM_p.sameFace_refl f_p, fun k => k.1, fun _ _ h => h,
      fun k => by rw [hfp_len, hCL_len]; exact k.2.trans_le (le_of_eq hω_len),
      fun k => (hω_lab ⟨k.1, by omega⟩).1⟩
  have huNS_ne : uN ≠ uS := fun hEq => by
    have hne : ringVert h 0 kN.1 ≠ ringVert h 0 kS.1 := fun h0 => by
      have := ringVert_inj (by omega) kN.2 kS.2 h0; dsimp [kN, kS] at this; omega
    exact Set.disjoint_left.mp (hMh.2.2.2.2.1 _ (ringVert_lt (by omega) kN.2) _ (ringVert_lt (by omega) kS.2) hne)
      (L.seg_in_branch kN uN huN_seg) (hEq ▸ L.seg_in_branch kS uS huS_seg)
  exact NodeMap.no_alternating_contacts_crosses hNMp hχp hApp hK_disj
    (hwalk_conn wk_NS) (hwalk_conn wk_EW)
    (hv_mem_ω uN huN_L) (hv_mem_ω uS huS_L) (hv_mem_ω uE huE_L) (hv_mem_ω uW huW_L)
    huNS_ne
    (fun z hz => by
      have hsv : Quot.mk NM_p.vStep z = Quot.mk NM_p.vStep fN := hNMp.2.2 z fN uN hz hfN
      rw [hsv]; exact SimpleGraph.Walk.start_mem_support wk_NS)
    (fun z hz => by
      have hsv : Quot.mk NM_p.vStep z = Quot.mk NM_p.vStep fS := hNMp.2.2 z fS uS hz hfS
      rw [hsv]; exact SimpleGraph.Walk.end_mem_support wk_NS)
    (fun z hz => by
      have hsv : Quot.mk NM_p.vStep z = Quot.mk NM_p.vStep fE := hNMp.2.2 z fE uE hz hfE
      rw [hsv]; exact SimpleGraph.Walk.start_mem_support wk_EW)
    (fun z hz => by
      have hsv : Quot.mk NM_p.vStep z = Quot.mk NM_p.vStep fW := hNMp.2.2 z fW uW hz hfW
      rw [hsv]; exact SimpleGraph.Walk.end_mem_support wk_EW)
    hcross_ω

/-! ## Part 5: Claim 9.E -/

private structure QuadrantData (p N : ℕ) (Q : Graph) (M_big : MinorModel) (NM : NodeMap) (r0 c0 : ℕ) where
  M_sq : MinorModel
  M_h : MinorModel
  L : PhysicalPerimeter Q (hParam p) 0 M_h
  C_L : List (Fin NM.F)
  u_fr : ℕ
  u_ctr : ℕ
  f_fr : Fin NM.F
  f_ctr : Fin NM.F
  hMsq : M_sq.IsModel (grid (hParam p + 2) (hParam p + 2)) Q
  hMh : M_h.IsModel (grid (hParam p) (hParam p)) Q
  hMsq_eq : ∀ r < hParam p + 2, ∀ col < hParam p + 2,
    M_sq.branchSet (gridVertex (hParam p + 2) r col) = M_big.branchSet (gridVertex N (r0 + r) (c0 + col))
  hMh_eq : ∀ r < hParam p, ∀ col < hParam p,
    M_h.branchSet (gridVertex (hParam p) r col) = M_sq.branchSet (gridVertex (hParam p + 2) (r + 1) (col + 1))
  hCL_cyc : NM.IsCycle C_L
  hCL_len : C_L.length = L.verts.length
  hCL_lab : ∀ (i : Fin L.verts.length) (hi : i.1 < C_L.length),
    NM.lab (C_L[i.1]'hi) = some L.verts[i] ∧
    NM.lab (NM.t0 (C_L[i.1]'hi)) = some (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i)))
  hu_fr : u_fr ∈ M_sq.branchSet (gridVertex (hParam p + 2) 0 (gridCenterRow p + 1))
  hf_fr : NM.lab f_fr = some u_fr
  hu_ctr : u_ctr ∈ M_sq.branchSet (gridVertex (hParam p + 2) (gridCenterRow p + 1) (gridCenterRow p + 1))
  hf_ctr : NM.lab f_ctr = some u_ctr
  hsep : ¬ NM.SameFaceSide C_L f_fr f_ctr

set_option maxHeartbeats 800000 in
private lemma build_quadrant_data {p N r0 c0 : ℕ} {Q : Graph} {M_big : MinorModel}
    {W' : Finset ℕ} {w_id : ℕ} {NM : NodeMap}
    (hR : r0 + (hParam p + 2) ≤ N) (hC : c0 + (hParam p + 2) ≤ N)
    (hMbig : M_big.IsModel (grid N N) Q)
    (hclean : ∀ r < hParam p + 2, ∀ col < hParam p + 2,
      ∀ v ∈ M_big.branchSet (gridVertex N (r0 + r) (c0 + col)), v ∉ W')
    (hNM : NM.IsValid) (hχ : NM.eulerChar = 2)
    (hNM_Q : ∀ u v, Q.adj.Adj u v → (if u ∈ W' then w_id else u) ≠ (if v ∈ W' then w_id else v) →
      ∃ z : Fin NM.F, NM.lab z = some (if u ∈ W' then w_id else u) ∧ NM.lab (NM.t0 z) = some (if v ∈ W' then w_id else v)) :
    Nonempty (QuadrantData p N Q M_big NM r0 c0) := by
  classical
  let h := hParam p
  let l := h + 2
  let c := gridCenterRow p
  let φW : ℕ → ℕ := fun v => if v ∈ W' then w_id else v
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  obtain ⟨M_sq, hMsq, hMsq_eq⟩ := extract_subgrid_model hR hC hMbig
  obtain ⟨M_h, hMh, hMh_eq⟩ := extract_subgrid_model (N := l) (m := h) (R₀ := 1) (C₀ := 1) (by dsimp [l]; omega) (by dsimp [l]; omega) hMsq
  have hMh_eq' : ∀ r < h, ∀ col < h, M_h.branchSet (gridVertex h r col) = M_sq.branchSet (gridVertex l (r + 1) (col + 1)) := by
    intro r hr col hcol; rw [hMh_eq r hr col hcol, Nat.add_comm 1 r, Nat.add_comm 1 col]
  obtain ⟨L⟩ := exists_physicalPerimeter (r := 0) (by omega) hMh
  have hL_nd : L.verts.Nodup := L.verts_nodup (by omega) hMh
  have hL_len8 : 8 ≤ L.verts.length := le_trans (ringLen_pos (by omega)) L.verts_len_ge
  have hsq_notW : ∀ r < l, ∀ col < l, ∀ v ∈ M_sq.branchSet (gridVertex l r col), v ∉ W' := by
    intro r hr col hcol v hv
    rw [hMsq_eq r hr col hcol] at hv
    exact hclean r hr col hcol v hv
  have hNM_sq : ∀ r₁ < l, ∀ c₁ < l, ∀ r₂ < l, ∀ c₂ < l,
      ∀ u ∈ M_sq.branchSet (gridVertex l r₁ c₁),
      ∀ v ∈ M_sq.branchSet (gridVertex l r₂ c₂),
      Q.adj.Adj u v → ∃ z : Fin NM.F, NM.lab z = some u ∧ NM.lab (NM.t0 z) = some v := by
    intro r₁ hr₁ c₁ hc₁ r₂ hr₂ c₂ hc₂ u hu v hv huv
    have huW : u ∉ W' := hsq_notW r₁ hr₁ c₁ hc₁ u hu
    have hvW : v ∉ W' := hsq_notW r₂ hr₂ c₂ hc₂ v hv
    have hφu : φW u = u := by simp [φW, huW]
    have hφv : φW v = v := by simp [φW, hvW]
    have hne : φW u ≠ φW v := by rw [hφu, hφv]; exact Q.adj.ne_of_adj huv
    obtain ⟨z, hzu, hzv⟩ := hNM_Q u v huv hne
    exact ⟨z, hφu ▸ hzu, hφv ▸ hzv⟩
  have hL_notW : ∀ v ∈ L.verts, v ∉ W' := by
    intro v hv
    obtain ⟨k, hk⟩ := L.verts_mem_iff.mp hv
    have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    have hv_sq : v ∈ M_sq.branchSet (gridVertex l ((ringCoord h 0 k.1).1 + 1) ((ringCoord h 0 k.1).2 + 1)) := by
      rw [← hMh_eq' _ (by omega) _ (by omega)]; exact L.seg_in_branch k v hk
    exact hsq_notW _ (by omega) _ (by omega) v hv_sq
  have hCL_ex : ∀ i : Fin L.verts.length, ∃ z : Fin NM.F,
      NM.lab z = some L.verts[i] ∧
      NM.lab (NM.t0 z) = some (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := by
    intro i
    have hadj := L.verts_cycle_adj (by omega) i
    have huW := hL_notW _ (List.getElem_mem i.2)
    have hvW := hL_notW _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) (Fin.pos i)))
    have hφu : φW L.verts[i] = L.verts[i] := by simp [φW, huW]
    have hφv : φW (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) =
        L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i)) := by simp [φW, hvW]
    have hne_φ : φW L.verts[i] ≠ φW (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      rw [hφu, hφv]; exact Q.adj.ne_of_adj hadj
    obtain ⟨z, hzu, hzv⟩ := hNM_Q _ _ hadj hne_φ
    exact ⟨z, hφu ▸ hzu, hφv ▸ hzv⟩
  let C_L : List (Fin NM.F) := List.ofFn fun i : Fin L.verts.length => (hCL_ex i).choose
  have hCL_len : C_L.length = L.verts.length := List.length_ofFn
  have hCL_lab : ∀ i : Fin L.verts.length,
      NM.lab (C_L[i.1]'(by omega)) = some L.verts[i] ∧
      NM.lab (NM.t0 (C_L[i.1]'(by omega))) = some (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (Fin.pos i))) := by
    intro i; simp only [C_L, List.getElem_ofFn]; exact (hCL_ex i).choose_spec
  have hCL_cyc : NM.IsCycle C_L := by
    refine ⟨by omega, fun i j hne hsv => hne ?_, fun i j hne hse => hne ?_, fun i => ?_⟩
    · have h1 := (hCL_lab ⟨i.1, by omega⟩).1
      have h2 := (hCL_lab ⟨j.1, by omega⟩).1
      have hEq : L.verts[i.1]'(by omega) = L.verts[j.1]'(by omega) :=
        Option.some.inj (h1.symm.trans ((cw_lab_sv hNM hsv).trans h2))
      exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hEq)
    · have hi := hCL_lab ⟨i.1, by omega⟩
      have hj := hCL_lab ⟨j.1, by omega⟩
      have hget : ∀ a b (ha : a < L.verts.length) (hb : b < L.verts.length), L.verts[a]'ha = L.verts[b]'hb → a = b :=
        fun a b ha hb h => (List.Nodup.getElem_inj_iff hL_nd).mp h
      have hmod_ne : ∀ a b, a < L.verts.length → b < L.verts.length →
          a = (b + 1) % L.verts.length → b = (a + 1) % L.verts.length → False := by
        intro a b ha hb h1 h2
        by_cases h1lt : b + 1 < L.verts.length <;> by_cases h2lt : a + 1 < L.verts.length
        · rw [Nat.mod_eq_of_lt h1lt] at h1; rw [Nat.mod_eq_of_lt h2lt] at h2; omega
        · have : a + 1 = L.verts.length := by omega
          rw [Nat.mod_eq_of_lt h1lt] at h1; rw [this, Nat.mod_self] at h2; omega
        · have : b + 1 = L.verts.length := by omega
          rw [this, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt h2lt] at h2; omega
        · have h1e : b + 1 = L.verts.length := by omega
          rw [h1e, Nat.mod_self] at h1; omega
      have hi1 : NM.lab C_L[i] = some (L.verts[i.1]'(by omega)) := hi.1
      have hi2 : NM.lab (NM.t0 C_L[i]) = some (L.verts[(i.1 + 1) % L.verts.length]'(Nat.mod_lt _ (by omega))) := hi.2
      have hj1 : NM.lab C_L[j] = some (L.verts[j.1]'(by omega)) := hj.1
      have hj2 : NM.lab (NM.t0 C_L[j]) = some (L.verts[(j.1 + 1) % L.verts.length]'(Nat.mod_lt _ (by omega))) := hj.2
      rcases (NM.sameEdge_iff hNM.1).mp hse.symm with hEq | hEq | hEq | hEq
      · exact Fin.ext (hget _ _ _ _ (Option.some.inj (hi1.symm.trans (hEq ▸ hj1))))
      · have h1 := hget _ _ _ _ (Option.some.inj (hi1.symm.trans (hEq ▸ hj2)))
        have h2 := hget _ _ _ _ (Option.some.inj (hi2.symm.trans (by rw [hEq, hNM.1.t0_t0]; exact hj1)))
        exact (hmod_ne i.1 j.1 (by omega) (by omega) h1 h2.symm).elim
      · exact Fin.ext (hget _ _ _ _ (Option.some.inj (hi1.symm.trans
          (by rw [hEq]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hj1))))
      · have h1 := hget _ _ _ _ (Option.some.inj (hi1.symm.trans
          (by rw [hEq, hNM.1.t0_t2]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hj2)))
        have h2 := hget _ _ _ _ (Option.some.inj (hi2.symm.trans
          (by rw [hEq, hNM.1.t0_t0]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans hj1)))
        exact (hmod_ne i.1 j.1 (by omega) (by omega) h1 h2.symm).elim
    · have h1 := (hCL_lab ⟨i.1, by omega⟩).2
      have h2 := (hCL_lab ⟨(i.1 + 1) % L.verts.length, Nat.mod_lt _ (by omega)⟩).1
      simp only [hCL_len] at h2 ⊢
      exact hNM.2.2 _ _ _ h1 h2
  have hMsq_adj_ex : ∀ {g₁ g₂ : ℕ}, (grid l l).adj.Adj g₁ g₂ →
      ∃ a ∈ M_sq.branchSet g₁, ∃ b ∈ M_sq.branchSet g₂, Q.adj.Adj a b := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, a, ha, b, hb, hjoin⟩ := hMsq.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid l l _ (List.getElem_mem hk)
    change a ∈ M_sq.branchSet ((grid l l).edges[k]'hk).1 at ha
    change b ∈ M_sq.branchSet ((grid l l).edges[k]'hk).2 at hb
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at ha; rw [h2] at hb
      have hab : a ≠ b := fun hEq => Set.disjoint_left.mp
        (hMsq.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) ha (hEq ▸ hb)
      exact ⟨a, ha, b, hb, ⟨hab, Q.edge ⟨M_sq.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at ha; rw [h2] at hb
      have hba : b ≠ a := fun hEq => Set.disjoint_left.mp
        (hMsq.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hb (hEq ▸ ha)
      exact ⟨b, hb, a, ha, ⟨hba, Q.edge ⟨M_sq.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  obtain ⟨u_fr, hu_fr, v_fr, hv_fr, hfr_adj⟩ :=
    hMsq_adj_ex (grid_adj_horiz (r := l) (c := l) (by omega : 0 < l) (by dsimp [l]; omega : c + 1 + 1 < l))
  obtain ⟨f_fr, hf_fr, _⟩ := hNM_sq 0 (by omega) (c + 1) (by dsimp [l]; omega) 0 (by omega) (c + 2) (by dsimp [l]; omega)
    u_fr hu_fr v_fr hv_fr hfr_adj
  obtain ⟨u_ctr, hu_ctr, v_ctr, hv_ctr, hctr_adj⟩ :=
    hMsq_adj_ex (grid_adj_horiz (r := l) (c := l) (by dsimp [l]; omega : c + 1 < l) (by dsimp [l]; omega : c + 1 + 1 < l))
  obtain ⟨f_ctr, hf_ctr, _⟩ := hNM_sq (c + 1) (by dsimp [l]; omega) (c + 1) (by dsimp [l]; omega)
    (c + 1) (by dsimp [l]; omega) (c + 2) (by dsimp [l]; omega) u_ctr hu_ctr v_ctr hv_ctr hctr_adj
  have hsep := subgrid_frame_separates_center hMsq hMh hMh_eq' L hNM hχ hNM_sq hCL_cyc hCL_len hCL_lab
    hu_fr hf_fr hu_ctr hf_ctr
  exact ⟨⟨M_sq, M_h, L, C_L, u_fr, u_ctr, f_fr, f_ctr, hMsq, hMh, hMsq_eq, hMh_eq',
    hCL_cyc, hCL_len, fun i _ => hCL_lab i, hu_fr, hf_fr, hu_ctr, hf_ctr, hsep⟩⟩

public section

set_option maxHeartbeats 1600000 in
/-- **Claim 9.E** (Section 9): Let `(J, Ω)` satisfy `RimHypotheses J Ω d b`,
let `F = residualGraph (rimAugGraph J Ω) V_F` contain a permitted pair `(C, E_C, W, E_H)`, and
let `U ⊆ V_F` be empty or connected in `F`. If the suffix quotient `Q = suffixQuotient F U` has no
square-grid hit (`SquareGridHit (rimParam d b) Q (rimAugGraph J Ω).n x`), then `Q` admits a tree
decomposition of width at most `planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)`. -/
theorem claim_9_E {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b)
    {V_F U : Finset ℕ}
    (hVF : V_F ⊆ Finset.range (rimAugGraph J Ω).n)
    (hU : U ⊆ V_F)
    (hU_conn : U = ∅ ∨ (residualGraph (rimAugGraph J Ω) V_F).IsConnectedSet (U : Set ℕ))
    {C E_C : List ℕ} {W E_H : Finset ℕ}
    (hP : IsPermittedPair J Ω d V_F C E_C W E_H)
    (hno_hit : ¬ ∃ x : ℕ,
      Nonempty (SquareGridHit (rimParam d b)
        (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) U)
        (rimAugGraph J Ω).n x)) :
    ∃ D : TreeDecomp,
      D.IsTreeDecomposition (suffixQuotient (residualGraph (rimAugGraph J Ω) V_F) U) ∧
      D.WidthAtMost (planarForcingBound ((2 * rimParam d b * (hParam (rimParam d b) + 2)) ^ 2)) := by
  classical
  let F := residualGraph (rimAugGraph J Ω) V_F
  let Q := suffixQuotient F U
  let p := rimParam d b
  let h := hParam p
  let l := h + 2
  let c := gridCenterRow p
  let N := 2 * p * l
  have hp4 : 4 ≤ p := by unfold p rimParam; omega
  have hh_eq : h = 2 * c + 1 := hParam_eq p
  have hh5 : 5 ≤ h := hParam_ge_five p
  have hF_n : F.n = (rimAugGraph J Ω).n := rfl
  have hQ_n : Q.n = F.n + 1 := rfl
  rw [Nat.pow_two]
  apply exists_treeDecomp_of_not_grid_minor (suffixQuotient_isSimple F U).1
  rintro ⟨M_big, hMbig⟩
  -- Helper: adjacent cells of `grid N N` have an edge in `Q`.
  have hMbig_adj : ∀ {g₁ g₂ : ℕ}, (grid N N).adj.Adj g₁ g₂ →
      ∃ u ∈ M_big.branchSet g₁, ∃ v ∈ M_big.branchSet g₂, Q.adj.Adj u v := by
    intro g₁ g₂ hadj
    obtain ⟨hne, e, he, hJ⟩ := hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hgm, u, hu, v, hv, hjoin⟩ := hMbig.2.2.2.2.2 ⟨k, hk⟩
    have hlt := grid_isValid N N _ (List.getElem_mem hk)
    change u ∈ M_big.branchSet ((grid N N).edges[k]'hk).1 at hu
    change v ∈ M_big.branchSet ((grid N N).edges[k]'hk).2 at hv
    rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hu; rw [h2] at hv
      have huv : u ≠ v := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h1 ▸ hlt.1) _ (h2 ▸ hlt.2) hne) hu (hEq ▸ hv)
      exact ⟨u, hu, v, hv, ⟨huv, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, hjoin⟩⟩
    · rw [h1] at hu; rw [h2] at hv
      have hvu : v ≠ u := fun hEq => Set.disjoint_left.mp
        (hMbig.2.2.2.2.1 _ (h2 ▸ hlt.2) _ (h1 ▸ hlt.1) hne) hv (hEq ▸ hu)
      exact ⟨v, hv, u, hu, ⟨hvu, Q.edge ⟨M_big.edge.getD k 0, hgm⟩, List.getElem_mem hgm, Or.symm hjoin⟩⟩
  have hMbig_disj : ∀ {r1 c1 r2 c2 : ℕ}, r1 < N → c1 < N → r2 < N → c2 < N → (r1 ≠ r2 ∨ c1 ≠ c2) →
      Disjoint (M_big.branchSet (gridVertex N r1 c1)) (M_big.branchSet (gridVertex N r2 c2)) := by
    intro r1 c1 r2 c2 hr1 hc1 hr2 hc2 hne
    refine hMbig.2.2.2.2.1 _ (gridVertex_lt hr1 hc1) _ (gridVertex_lt hr2 hc2) fun hEq => ?_
    have := gridVertex_inj hc1 hc2 hEq; rcases hne with h1 | h2 <;> omega
  -- Step 1: No `W'`-rooted `p × p` grid minor in `Q`, and sphere `NodeMap` `NM` for `Q / W'`.
  let mapQ : ℕ → ℕ := fun v => if v ∈ U then F.n else v
  let W' : Finset ℕ := W.image mapQ
  let w_id : ℕ := F.n + 1
  let φW : ℕ → ℕ := fun v => if v ∈ W' then w_id else v
  have hno_root : ¬ ∃ M_p : MinorModel, M_p.IsModel (grid p p) Q ∧ M_p.IsRootedIn (grid p p) (W' : Set ℕ) :=
    quotient_no_rooted_grid hH hVF hU hU_conn hP
  obtain ⟨NM, hNM, hχ, hNM_Q⟩ := quotient_contract_W_sphere_nodeMap hH hVF hU hU_conn hP
  -- Step 2: Find 3 pairwise-disjoint `W'`-free `l × l` subgrids in quadrants `(0, 0)`, `(0, p*l)`, `(p*l, 0)`.
  let quadR : Fin 3 → ℕ := fun q => if q.1 = 2 then p * l else 0
  let quadC : Fin 3 → ℕ := fun q => if q.1 = 1 then p * l else 0
  have hN_eq : N = p * l + p * l := by dsimp [N]; rw [Nat.two_mul, Nat.add_mul]
  have hN_pos : 0 < N := by dsimp [N, l]; exact Nat.mul_pos (by omega) (by omega)
  have hquad_bd : ∀ q : Fin 3, quadR q + p * l ≤ N ∧ quadC q + p * l ≤ N := by
    intro q; dsimp only [quadR, quadC]
    split_ifs <;> (constructor <;> omega)
  have hclean_ex : ∀ q : Fin 3, ∃ ab : ℕ × ℕ,
      ab.1 < p ∧ ab.2 < p ∧
      ∀ r < l, ∀ col < l,
        ∀ v ∈ M_big.branchSet (gridVertex N (quadR q + ab.1 * l + r) (quadC q + ab.2 * l + col)), v ∉ W' := by
    intro q
    obtain ⟨a, ha, b, hb, hclean⟩ := find_clean_subgrid_in_quadrant (by omega) (by omega)
      (hquad_bd q).1 (hquad_bd q).2 hMbig hno_root
    exact ⟨(a, b), ha, hb, hclean⟩
  let r0 : Fin 3 → ℕ := fun q => quadR q + (hclean_ex q).choose.1 * l
  let c0 : Fin 3 → ℕ := fun q => quadC q + (hclean_ex q).choose.2 * l
  have hrc0_bd : ∀ q : Fin 3, r0 q + l ≤ quadR q + p * l ∧ c0 q + l ≤ quadC q + p * l := by
    intro q
    have ha := (hclean_ex q).choose_spec.1
    have hb := (hclean_ex q).choose_spec.2.1
    have h1 : ((hclean_ex q).choose.1 + 1) * l ≤ p * l := Nat.mul_le_mul_right l ha
    have h2 : ((hclean_ex q).choose.2 + 1) * l ≤ p * l := Nat.mul_le_mul_right l hb
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    dsimp only [r0, c0]; exact ⟨by omega, by omega⟩
  have hrc0_N : ∀ q : Fin 3, r0 q + l ≤ N ∧ c0 q + l ≤ N := fun q =>
    ⟨(hrc0_bd q).1.trans (hquad_bd q).1, (hrc0_bd q).2.trans (hquad_bd q).2⟩
  have hMh_strict : ∀ q : Fin 3, r0 q + h + 1 < N ∧ c0 q + h + 1 < N := fun q => by
    have := hrc0_N q; dsimp only [l] at this; omega
  have hclean : ∀ q : Fin 3, ∀ r < l, ∀ col < l,
      ∀ v ∈ M_big.branchSet (gridVertex N (r0 q + r) (c0 q + col)), v ∉ W' := fun q =>
    (hclean_ex q).choose_spec.2.2
  have hquad_disj : ∀ {q₁ q₂ : Fin 3}, q₁ ≠ q₂ →
      ∀ r₁ < l, ∀ c₁ < l, ∀ r₂ < l, ∀ c₂ < l,
        r0 q₁ + r₁ ≠ r0 q₂ + r₂ ∨ c0 q₁ + c₁ ≠ c0 q₂ + c₂ := by
    intro q₁ q₂ hne r₁ hr₁ c₁ hc₁ r₂ hr₂ c₂ hc₂
    have h1 := hrc0_bd q₁; have h2 := hrc0_bd q₂
    have hge1 : quadR q₁ ≤ r0 q₁ ∧ quadC q₁ ≤ c0 q₁ := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    have hge2 : quadR q₂ ≤ r0 q₂ ∧ quadC q₂ ≤ c0 q₂ := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    dsimp only [quadR, quadC] at h1 h2 hge1 hge2
    fin_cases q₁ <;> fin_cases q₂ <;> simp_all <;> omega
  -- Step 3: For each `q : Fin 3`, unpack `QuadrantData` via `build_quadrant_data`!
  let qd : ∀ q : Fin 3, QuadrantData p N Q M_big NM (r0 q) (c0 q) := fun q =>
    Classical.choice (build_quadrant_data (hrc0_N q).1 (hrc0_N q).2 hMbig (hclean q) hNM hχ hNM_Q)
  let M_sq : Fin 3 → MinorModel := fun q => (qd q).M_sq
  let M_h : Fin 3 → MinorModel := fun q => (qd q).M_h
  let L : ∀ q : Fin 3, PhysicalPerimeter Q h 0 (M_h q) := fun q => (qd q).L
  let C_L : Fin 3 → List (Fin NM.F) := fun q => (qd q).C_L
  let u_fr : Fin 3 → ℕ := fun q => (qd q).u_fr
  let u_ctr : Fin 3 → ℕ := fun q => (qd q).u_ctr
  let f_fr : Fin 3 → Fin NM.F := fun q => (qd q).f_fr
  let f_ctr : Fin 3 → Fin NM.F := fun q => (qd q).f_ctr
  have hspec := fun q : Fin 3 =>
    And.intro (qd q).hMsq (And.intro (qd q).hMh (And.intro (qd q).hMsq_eq (And.intro (qd q).hMh_eq
      (And.intro (qd q).hCL_cyc (And.intro (qd q).hCL_len (And.intro (qd q).hCL_lab
        (And.intro (qd q).hu_fr (And.intro (qd q).hf_fr (And.intro (qd q).hu_ctr
          (And.intro (qd q).hf_ctr (qd q).hsep))))))))))
  -- Helper: any `Q`-walk avoiding `(L q).verts` lifts under `φW` to `NM.SameFaceSide (C_L q)`!
  have hwid_notL : ∀ q : Fin 3, w_id ∉ (L q).verts := by
    intro q hw
    have hlt := (L q).verts_sub_n (by omega) (qd q).hMh w_id hw
    dsimp only [w_id] at hlt; rw [hQ_n] at hlt; omega
  have hnot_onCL : ∀ q : Fin 3, ∀ z : Fin NM.F, ∀ v, v ∉ (L q).verts → NM.lab z = some v → ¬ NM.OnCycle (C_L q) z := by
    intro q z v hvL hzv ⟨c_f, hc_f, hse⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have hlen : (C_L q).length = (L q).verts.length := (qd q).hCL_len
    have hiL : i < (L q).verts.length := hlen ▸ hi
    have h1 := (qd q).hCL_lab ⟨i, hiL⟩ hi
    apply hvL
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · rw [hEq, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem hiL
    · rw [hEq, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
    · rw [hEq, (hNM.2.1 _).2, h1.1] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem hiL
    · rw [hEq, hNM.1.t0_t2, (hNM.2.1 _).2, h1.2] at hzv; rw [← Option.some.inj hzv]; exact List.getElem_mem _
  have hsame_v_CL : ∀ q : Fin 3, ∀ v, v ∉ (L q).verts →
      ∀ z₁ z₂ : Fin NM.F, NM.lab z₁ = some v → NM.lab z₂ = some v → NM.SameFaceSide (C_L q) z₁ z₂ := by
    intro q v hvL z₁ z₂ h1 h2
    have hv := Map.sameVertex_iff_eqvGen.mp (hNM.2.2 z₁ z₂ v h1 h2)
    have hwalk : ∀ {a b : Fin NM.F}, Relation.EqvGen NM.vStep a b → NM.lab a = some v → NM.SameFaceSide (C_L q) a b := by
      intro a b hab; induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm a b hab ih => intro hb; exact (ih ((cw_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr hab)).trans hb)).symm
      | trans a m b h1' h2' ih1 ih2 =>
        intro ha; exact Relation.EqvGen.trans _ m _ (ih1 ha) (ih2 ((cw_lab_sv hNM (Map.sameVertex_iff_eqvGen.mpr h1')).symm.trans ha))
      | rel a b hab =>
        intro ha; rcases hab with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_onCL q a v hvL ha⟩)
    exact hwalk hv h1
  have hφW_notL : ∀ q : Fin 3, ∀ v, v ∉ (L q).verts → φW v ∉ (L q).verts := by
    intro q v hv; dsimp only [φW]; split_ifs
    · exact hwid_notL q
    · exact hv
  have hlift_Qwalk : ∀ q : Fin 3, ∀ {a b : ℕ} (w : Q.adj.Walk a b),
      (∀ v ∈ w.support, v ∉ (L q).verts) →
      ∀ fa : Fin NM.F, NM.lab fa = some (φW a) →
      ∃ fb : Fin NM.F, NM.lab fb = some (φW b) ∧ NM.SameFaceSide (C_L q) fa fb := by
    intro q a b w; induction w with
    | @nil a => intro _ fa hfa; exact ⟨fa, hfa, Relation.EqvGen.refl _⟩
    | @cons a x b hax rest ih =>
      intro hnoL fa hfa
      have ha_notL : a ∉ (L q).verts := hnoL a (SimpleGraph.Walk.start_mem_support _)
      have hrest_notL : ∀ v ∈ rest.support, v ∉ (L q).verts := fun v hv =>
        hnoL v (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
      by_cases hφeq : φW a = φW x
      · exact ih hrest_notL fa (hφeq ▸ hfa)
      · obtain ⟨z, hza, hzx⟩ := hNM_Q a x hax hφeq
        have hfa_z : NM.SameFaceSide (C_L q) fa z := hsame_v_CL q (φW a) (hφW_notL q a ha_notL) fa z hfa hza
        have hz_t0 : NM.SameFaceSide (C_L q) z (NM.t0 z) := Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        obtain ⟨fb, hfb, hside⟩ := ih hrest_notL (NM.t0 z) hzx
        exact ⟨fb, hfb, Relation.EqvGen.trans _ z _ hfa_z (Relation.EqvGen.trans _ (NM.t0 z) _ hz_t0 hside)⟩
  -- Helper: any cell `(r, col)` of `grid N N` outside `M_h q` connects in `Q` to `(N - 1, N - 1)` avoiding `(L q).verts`!
  have hcell_notL : ∀ q : Fin 3, ∀ r < N, ∀ col < N,
      ¬ (r0 q + 1 ≤ r ∧ r ≤ r0 q + h ∧ c0 q + 1 ≤ col ∧ col ≤ c0 q + h) →
      ∀ v ∈ M_big.branchSet (gridVertex N r col), v ∉ (L q).verts := by
    intro q r hr col hcol hnot v hv hvL
    obtain ⟨k, hk⟩ := (L q).verts_mem_iff.mp hvL
    have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    let rk := (ringCoord h 0 k.1).1
    let ck := (ringCoord h 0 k.1).2
    have hv_big : v ∈ M_big.branchSet (gridVertex N (r0 q + (rk + 1)) (c0 q + (ck + 1))) := by
      rw [← (hspec q).2.2.1 (rk + 1) (by dsimp [rk, l]; omega) (ck + 1) (by dsimp [ck, l]; omega),
          ← (hspec q).2.2.2.1 rk (by dsimp [rk]; omega) ck (by dsimp [ck]; omega)]
      exact (L q).seg_in_branch k v hk
    have hne : r ≠ r0 q + (rk + 1) ∨ col ≠ c0 q + (ck + 1) := by
      by_contra hEq; push Not at hEq; apply hnot; dsimp [rk, ck] at hEq; omega
    exact Set.disjoint_left.mp (hMbig_disj hr hcol (by have := hMh_strict q; dsimp [rk]; omega) (by have := hMh_strict q; dsimp [ck]; omega) hne) hv hv_big
  -- A straight row or column walk in `grid N N` between cells outside `M_h q` lifts to a `Q`-walk avoiding `(L q).verts`!
  have hgrid_walk_Q : ∀ q : Fin 3, ∀ (cells : List (ℕ × ℕ)) (hne : cells ≠ []),
      (∀ rc ∈ cells, rc.1 < N ∧ rc.2 < N ∧ ¬ (r0 q + 1 ≤ rc.1 ∧ rc.1 ≤ r0 q + h ∧ c0 q + 1 ≤ rc.2 ∧ rc.2 ≤ c0 q + h)) →
      (∀ i (hi : i + 1 < cells.length),
        (grid N N).adj.Adj (gridVertex N (cells[i]'(by omega)).1 (cells[i]'(by omega)).2)
          (gridVertex N (cells[i + 1]'hi).1 (cells[i + 1]'hi).2)) →
      ∀ a ∈ M_big.branchSet (gridVertex N (cells.head hne).1 (cells.head hne).2),
      ∀ b ∈ M_big.branchSet (gridVertex N (cells.getLast hne).1 (cells.getLast hne).2),
      ∃ w : Q.adj.Walk a b, ∀ v ∈ w.support, v ∉ (L q).verts := by
    intro q cells
    induction cells with
    | nil => intro hne; exact absurd rfl hne
    | cons rc rest ih =>
      intro _ hok hadj a ha b hb
      cases rest with
      | nil =>
        have hrc := hok rc (List.mem_cons_self ..)
        obtain ⟨w_ind⟩ := (hMbig.2.2.2.1 _ (gridVertex_lt hrc.1 hrc.2.1)).preconnected ⟨a, ha⟩ ⟨b, hb⟩
        let hom : (Q.adj.induce (M_big.branchSet (gridVertex N rc.1 rc.2))) →g Q.adj :=
          (SimpleGraph.Embedding.induce _).toHom
        refine ⟨w_ind.map hom, fun v hv => ?_⟩
        have hv' : v ∈ w_ind.support.map hom := SimpleGraph.Walk.support_map hom w_ind ▸ hv
        rw [List.mem_map] at hv'
        obtain ⟨t, _, rfl⟩ := hv'
        exact hcell_notL q rc.1 hrc.1 rc.2 hrc.2.1 hrc.2.2 t.1 t.2
      | cons rc₂ rest' =>
        have hrc := hok rc (List.mem_cons_self ..)
        have hrc₂ := hok rc₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have h01 := hadj 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
        obtain ⟨x, hx, y, hy, hxyQ⟩ := hMbig_adj h01
        obtain ⟨w1_ind⟩ := (hMbig.2.2.2.1 _ (gridVertex_lt hrc.1 hrc.2.1)).preconnected ⟨a, ha⟩ ⟨x, hx⟩
        let hom : (Q.adj.induce (M_big.branchSet (gridVertex N rc.1 rc.2))) →g Q.adj :=
          (SimpleGraph.Embedding.induce _).toHom
        let w1 : Q.adj.Walk a x := w1_ind.map hom
        obtain ⟨w2, hw2⟩ := ih (List.cons_ne_nil _ _)
          (fun p hp => hok p (List.mem_cons_of_mem _ hp))
          (fun i hi => by
            have := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
            simpa only [List.getElem_cons_succ] using this)
          y hy b (by simpa [List.getLast_cons (List.cons_ne_nil rc₂ rest')] using hb)
        refine ⟨w1.append (.cons hxyQ w2), fun v hv => ?_⟩
        rcases cw_mem_support_append _ _ hv with h1 | h2
        · change v ∈ (w1_ind.map hom).support at h1
          rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
          obtain ⟨t, _, rfl⟩ := h1
          exact hcell_notL q rc.1 hrc.1 rc.2 hrc.2.1 hrc.2.2 t.1 t.2
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
          rcases h2 with h2eq | h2'
          · rw [h2eq]; exact hcell_notL q rc.1 hrc.1 rc.2 hrc.2.1 hrc.2.2 x hx
          · exact hw2 v h2'
  -- Every cell `(r, col)` outside `M_h q` connects to `(N - 1, N - 1)` avoiding `(L q).verts`!
  have hreach_corner : ∀ q : Fin 3, ∀ r < N, ∀ col < N,
      ¬ (r0 q + 1 ≤ r ∧ r ≤ r0 q + h ∧ c0 q + 1 ≤ col ∧ col ≤ c0 q + h) →
      ∀ a ∈ M_big.branchSet (gridVertex N r col),
      ∀ b ∈ M_big.branchSet (gridVertex N (N - 1) (N - 1)),
      ∃ w : Q.adj.Walk a b, ∀ v ∈ w.support, v ∉ (L q).verts := by
    intro q r hr col hcol hnot a ha b hb
    have hst := hMh_strict q
    by_cases hr_out : r < r0 q + 1 ∨ r0 q + h < r
    · let seg1 : List (ℕ × ℕ) := List.ofFn fun i : Fin (N - col) => (r, col + i.1)
      let seg2 : List (ℕ × ℕ) := List.ofFn fun i : Fin (N - 1 - r) => (r + 1 + i.1, N - 1)
      let cells := seg1 ++ seg2
      have hne1 : seg1 ≠ [] := by intro h0; have := congrArg List.length h0; simp [seg1] at this; omega
      have hne : cells ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 seg2
      have hhead : cells.head hne = (r, col) := by
        rw [List.head_append_of_ne_nil hne1]; simp [seg1, List.head_eq_getElem_zero]
      have hlast : cells.getLast hne = (N - 1, N - 1) := by
        by_cases h2e : seg2 = []
        · have hrN : r = N - 1 := by
            have := congrArg List.length h2e; simp [seg2] at this; omega
          simp only [cells, h2e, List.append_nil]
          rw [List.getLast_eq_getElem]; simp only [seg1, List.length_ofFn, List.getElem_ofFn]
          ext <;> omega
        · have h2pos : 0 < N - 1 - r := by
            by_contra h0; apply h2e; apply List.eq_nil_of_length_eq_zero; simp [seg2]; omega
          rw [List.getLast_append_of_ne_nil _ h2e, List.getLast_eq_getElem]
          simp only [seg2, List.length_ofFn, List.getElem_ofFn]; ext <;> omega
      refine hgrid_walk_Q q cells hne ?_ ?_ a (by rw [hhead]; exact ha) b (by rw [hlast]; exact hb)
      · intro p hp
        simp only [cells, seg1, seg2, List.mem_append, List.mem_ofFn] at hp
        rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨hr, by omega, by rcases hr_out with h1 | h1 <;> omega⟩
        · exact ⟨by omega, by omega, by omega⟩
      · intro i hi
        simp only [cells, seg1, seg2, List.length_append, List.length_ofFn] at hi
        by_cases h1 : i + 1 < N - col
        · rw [List.getElem_append_left (by simp [seg1]; omega), List.getElem_append_left (by simp [seg1]; omega)]
          simp only [seg1, List.getElem_ofFn, show col + (i + 1) = (col + i) + 1 by omega]
          exact grid_adj_horiz (r := N) (c := N) hr (by omega)
        · by_cases h2 : i < N - col
          · rw [List.getElem_append_left (by simp [seg1]; omega), List.getElem_append_right (by simp [seg1]; omega)]
            simp only [seg1, seg2, List.getElem_ofFn, List.length_ofFn,
              show col + i = N - 1 by omega, show i + 1 - (N - col) = 0 by omega, Nat.add_zero]
            exact grid_adj_vert (r := N) (c := N) (by omega) (by omega)
          · rw [List.getElem_append_right (by simp [seg1]; omega), List.getElem_append_right (by simp [seg1]; omega)]
            simp only [seg1, seg2, List.getElem_ofFn, List.length_ofFn]
            rw [show r + 1 + (i + 1 - (N - col)) = (r + 1 + (i - (N - col))) + 1 by omega]
            exact grid_adj_vert (r := N) (c := N) (by omega) (by omega)
    · have hcol_out : col < c0 q + 1 ∨ c0 q + h < col := by omega
      let seg1 : List (ℕ × ℕ) := List.ofFn fun i : Fin (N - r) => (r + i.1, col)
      let seg2 : List (ℕ × ℕ) := List.ofFn fun i : Fin (N - 1 - col) => (N - 1, col + 1 + i.1)
      let cells := seg1 ++ seg2
      have hne1 : seg1 ≠ [] := by intro h0; have := congrArg List.length h0; simp [seg1] at this; omega
      have hne : cells ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 seg2
      have hhead : cells.head hne = (r, col) := by
        rw [List.head_append_of_ne_nil hne1]; simp [seg1, List.head_eq_getElem_zero]
      have hlast : cells.getLast hne = (N - 1, N - 1) := by
        by_cases h2e : seg2 = []
        · have hcN : col = N - 1 := by
            have := congrArg List.length h2e; simp [seg2] at this; omega
          simp only [cells, h2e, List.append_nil]
          rw [List.getLast_eq_getElem]; simp only [seg1, List.length_ofFn, List.getElem_ofFn]
          ext <;> omega
        · have h2pos : 0 < N - 1 - col := by
            by_contra h0; apply h2e; apply List.eq_nil_of_length_eq_zero; simp [seg2]; omega
          rw [List.getLast_append_of_ne_nil _ h2e, List.getLast_eq_getElem]
          simp only [seg2, List.length_ofFn, List.getElem_ofFn]; ext <;> omega
      refine hgrid_walk_Q q cells hne ?_ ?_ a (by rw [hhead]; exact ha) b (by rw [hlast]; exact hb)
      · intro p hp
        simp only [cells, seg1, seg2, List.mem_append, List.mem_ofFn] at hp
        rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨by omega, hcol, by rcases hcol_out with h1 | h1 <;> omega⟩
        · exact ⟨by omega, by omega, by omega⟩
      · intro i hi
        simp only [cells, seg1, seg2, List.length_append, List.length_ofFn] at hi
        by_cases h1 : i + 1 < N - r
        · rw [List.getElem_append_left (by simp [seg1]; omega), List.getElem_append_left (by simp [seg1]; omega)]
          simp only [seg1, List.getElem_ofFn, show r + (i + 1) = (r + i) + 1 by omega]
          exact grid_adj_vert (r := N) (c := N) (by omega) hcol
        · by_cases h2 : i < N - r
          · rw [List.getElem_append_left (by simp [seg1]; omega), List.getElem_append_right (by simp [seg1]; omega)]
            simp only [seg1, seg2, List.getElem_ofFn, List.length_ofFn,
              show r + i = N - 1 by omega, show i + 1 - (N - r) = 0 by omega, Nat.add_zero]
            exact grid_adj_horiz (r := N) (c := N) (by omega) (by omega)
          · rw [List.getElem_append_right (by simp [seg1]; omega), List.getElem_append_right (by simp [seg1]; omega)]
            simp only [seg1, seg2, List.getElem_ofFn, List.length_ofFn]
            rw [show col + 1 + (i + 1 - (N - r)) = (col + 1 + (i - (N - r))) + 1 by omega]
            exact grid_adj_horiz (r := N) (c := N) (by omega) (by omega)
  -- Pick a fixed vertex `u_cor ∈ M_big.branchSet (gridVertex N (N - 1) (N - 1))`.
  obtain ⟨⟨u_cor, hu_cor⟩⟩ := (hMbig.2.2.2.1 (gridVertex N (N - 1) (N - 1))
    (gridVertex_lt (r := N) (c := N) (by omega) (by omega))).nonempty
  -- Helper: any vertex `v` in a cell of `M_big` outside `M_h q` with `NM.lab f = some (φW v)` lies on the `f_fr q`-side of `C_L q`!
  have houtside_side : ∀ q : Fin 3, ∀ r < N, ∀ col < N,
      ¬ (r0 q + 1 ≤ r ∧ r ≤ r0 q + h ∧ c0 q + 1 ≤ col ∧ col ≤ c0 q + h) →
      ∀ v ∈ M_big.branchSet (gridVertex N r col),
      ∀ fv : Fin NM.F, NM.lab fv = some (φW v) → NM.SameFaceSide (C_L q) (f_fr q) fv := by
    intro q r hr col hcol hnot v hv fv hfv
    have hufr_big : u_fr q ∈ M_big.branchSet (gridVertex N (r0 q + 0) (c0 q + (c + 1))) := by
      rw [← (hspec q).2.2.1 0 (by omega) (c + 1) (by omega)]
      exact (hspec q).2.2.2.2.2.2.2.1
    have hufr_notW : u_fr q ∉ W' := hclean q 0 (by dsimp [l]; omega) (c + 1) (by dsimp [l]; omega) _ hufr_big
    have hφ_ufr : φW (u_fr q) = u_fr q := by simp [φW, hufr_notW]
    obtain ⟨w1, hw1⟩ := hreach_corner q (r0 q + 0) (by have := hrc0_N q; omega) (c0 q + (c + 1)) (by have := hrc0_N q; dsimp [l] at this; omega)
      (by omega) (u_fr q) hufr_big u_cor hu_cor
    obtain ⟨w2, hw2⟩ := hreach_corner q r hr col hcol hnot v hv u_cor hu_cor
    have hw_comb : ∀ x ∈ (w1.append w2.reverse).support, x ∉ (L q).verts := fun x hx => by
      rcases cw_mem_support_append _ _ hx with h1 | h2
      · exact hw1 x h1
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact hw2 x h2
    obtain ⟨fv', hfv', hside⟩ := hlift_Qwalk q (w1.append w2.reverse) hw_comb (f_fr q)
      (by rw [hφ_ufr]; exact (hspec q).2.2.2.2.2.2.2.2.1)
    have hv_notL : v ∉ (L q).verts := hcell_notL q r hr col hcol hnot v hv
    exact Relation.EqvGen.trans _ fv' _ hside (hsame_v_CL q (φW v) (hφW_notL q v hv_notL) fv' fv hfv' hfv)
  -- For `q₁ ≠ q₂`, every vertex `v ∈ (L q₂).verts` (and `u_ctr q₁`) lies on the `f_fr`-side of the other cycle!
  have hL_on_other_outside : ∀ {q₁ q₂ : Fin 3}, q₁ ≠ q₂ → ∀ v ∈ (L q₂).verts,
      ∀ fv : Fin NM.F, NM.lab fv = some v → NM.SameFaceSide (C_L q₁) (f_fr q₁) fv := by
    intro q₁ q₂ hne v hvL fv hfv
    obtain ⟨k, hk⟩ := (L q₂).verts_mem_iff.mp hvL
    have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    let r2 := (ringCoord h 0 k.1).1 + 1
    let c2 := (ringCoord h 0 k.1).2 + 1
    have hv_big : v ∈ M_big.branchSet (gridVertex N (r0 q₂ + r2) (c0 q₂ + c2)) := by
      rw [← (hspec q₂).2.2.1 r2 (by dsimp [r2, l]; omega) c2 (by dsimp [c2, l]; omega),
          ← (hspec q₂).2.2.2.1 _ (by omega) _ (by omega)]
      exact (L q₂).seg_in_branch k v hk
    have hv_notW : v ∉ W' := hclean q₂ r2 (by dsimp [r2, l]; omega) c2 (by dsimp [c2, l]; omega) v hv_big
    have hφv : φW v = v := by simp [φW, hv_notW]
    have hnot : ¬ (r0 q₁ + 1 ≤ r0 q₂ + r2 ∧ r0 q₂ + r2 ≤ r0 q₁ + h ∧ c0 q₁ + 1 ≤ c0 q₂ + c2 ∧ c0 q₂ + c2 ≤ c0 q₁ + h) := by
      rintro ⟨h1, h2, h3, h4⟩
      have hd := hquad_disj hne (r0 q₂ + r2 - r0 q₁) (by dsimp [l]; omega) (c0 q₂ + c2 - c0 q₁) (by dsimp [l]; omega)
        r2 (by dsimp [r2, l]; omega) c2 (by dsimp [c2, l]; omega)
      omega
    exact houtside_side q₁ (r0 q₂ + r2) (by have := hrc0_N q₂; dsimp [r2] at *; omega)
      (c0 q₂ + c2) (by have := hrc0_N q₂; dsimp [c2] at *; omega) hnot v hv_big fv (hφv.symm ▸ hfv)
  have hctr_on_other_outside : ∀ {q₁ q₂ : Fin 3}, q₁ ≠ q₂ →
      NM.SameFaceSide (C_L q₁) (f_fr q₁) (f_ctr q₂) := by
    intro q₁ q₂ hne
    have huc_big : u_ctr q₂ ∈ M_big.branchSet (gridVertex N (r0 q₂ + (c + 1)) (c0 q₂ + (c + 1))) := by
      rw [← (hspec q₂).2.2.1 (c + 1) (by omega) (c + 1) (by omega)]
      exact (hspec q₂).2.2.2.2.2.2.2.2.2.1
    have huc_notW : u_ctr q₂ ∉ W' := hclean q₂ (c + 1) (by dsimp [l]; omega) (c + 1) (by dsimp [l]; omega) _ huc_big
    have hφu : φW (u_ctr q₂) = u_ctr q₂ := by simp [φW, huc_notW]
    have hnot : ¬ (r0 q₁ + 1 ≤ r0 q₂ + (c + 1) ∧ r0 q₂ + (c + 1) ≤ r0 q₁ + h ∧
        c0 q₁ + 1 ≤ c0 q₂ + (c + 1) ∧ c0 q₂ + (c + 1) ≤ c0 q₁ + h) := by
      rintro ⟨h1, h2, h3, h4⟩
      have hd := hquad_disj hne (r0 q₂ + (c + 1) - r0 q₁) (by dsimp [l]; omega) (c0 q₂ + (c + 1) - c0 q₁) (by dsimp [l]; omega)
        (c + 1) (by dsimp [l]; omega) (c + 1) (by dsimp [l]; omega)
      omega
    exact houtside_side q₁ (r0 q₂ + (c + 1)) (by have := hrc0_N q₂; dsimp [l] at this; omega)
      (c0 q₂ + (c + 1)) (by have := hrc0_N q₂; dsimp [l] at this; omega)
      hnot (u_ctr q₂) huc_big (f_ctr q₂) (by rw [hφu]; exact (hspec q₂).2.2.2.2.2.2.2.2.2.2.1)
  -- Step 4: Define `ClosedDisk q` and show `ClosedDisk q₁` and `ClosedDisk q₂` are pairwise disjoint!
  let ClosedDisk : Fin 3 → Set ℕ := fun q =>
    {v | v ∈ (L q).verts ∨ ∃ f : Fin NM.F, NM.lab f = some v ∧ NM.SameFaceSide (C_L q) (f_ctr q) f}
  have honC_lab_q : ∀ q : Fin 3, ∀ z : Fin NM.F, NM.OnCycle (C_L q) z → ∃ w ∈ (L q).verts, NM.lab z = some w := by
    rintro q z ⟨c_f, hc_f, hse⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_f
    have hlen : (C_L q).length = (L q).verts.length := (hspec q).2.2.2.2.2.1
    have h1 := (hspec q).2.2.2.2.2.2.1 ⟨j, hlen ▸ hj⟩ hj
    rcases (NM.sameEdge_iff hNM.1).mp hse with hEq | hEq | hEq | hEq
    · exact ⟨(L q).verts[j]'(by omega), List.getElem_mem _, hEq ▸ h1.1⟩
    · exact ⟨(L q).verts[(j + 1) % (L q).verts.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _, hEq ▸ h1.2⟩
    · exact ⟨(L q).verts[j]'(by omega), List.getElem_mem _,
        hEq ▸ (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans h1.1⟩
    · exact ⟨(L q).verts[(j + 1) % (L q).verts.length]'(Nat.mod_lt _ (by omega)), List.getElem_mem _,
        by rw [hEq, hNM.1.t0_t2]; exact (cw_lab_sv hNM (NM.sameVertex_t2 _)).symm.trans h1.2⟩
  have hdisk_disj : ∀ {q₁ q₂ : Fin 3}, q₁ ≠ q₂ → Disjoint (ClosedDisk q₁) (ClosedDisk q₂) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have hsep1 := (hspec q₁).2.2.2.2.2.2.2.2.2.2.2
    have hsep2 := (hspec q₂).2.2.2.2.2.2.2.2.2.2.2
    rcases hv1 with h1L | ⟨f1, hf1, h1s⟩ <;> rcases hv2 with h2L | ⟨f2, hf2, h2s⟩
    · -- Both in `L q₁` and `L q₂`: impossible since quadrants are disjoint!
      obtain ⟨k1, hk1⟩ := (L q₁).verts_mem_iff.mp h1L
      obtain ⟨k2, hk2⟩ := (L q₂).verts_mem_iff.mp h2L
      have hb1 := ringCoord_bounds (h := h) (r := 0) (by omega) k1.2
      have hb2 := ringCoord_bounds (h := h) (r := 0) (by omega) k2.2
      let r1 := (ringCoord h 0 k1.1).1; let c1 := (ringCoord h 0 k1.1).2
      let r2 := (ringCoord h 0 k2.1).1; let c2 := (ringCoord h 0 k2.1).2
      have hv_b1 : v ∈ M_big.branchSet (gridVertex N (r0 q₁ + (r1 + 1)) (c0 q₁ + (c1 + 1))) := by
        rw [← (hspec q₁).2.2.1 (r1 + 1) (by dsimp [r1, l]; omega) (c1 + 1) (by dsimp [c1, l]; omega),
            ← (hspec q₁).2.2.2.1 r1 (by dsimp [r1]; omega) c1 (by dsimp [c1]; omega)]
        exact (L q₁).seg_in_branch k1 v hk1
      have hv_b2 : v ∈ M_big.branchSet (gridVertex N (r0 q₂ + (r2 + 1)) (c0 q₂ + (c2 + 1))) := by
        rw [← (hspec q₂).2.2.1 (r2 + 1) (by dsimp [r2, l]; omega) (c2 + 1) (by dsimp [c2, l]; omega),
            ← (hspec q₂).2.2.2.1 r2 (by dsimp [r2]; omega) c2 (by dsimp [c2]; omega)]
        exact (L q₂).seg_in_branch k2 v hk2
      exact Set.disjoint_left.mp (hMbig_disj (by have := hrc0_N q₁; dsimp [r1, l] at *; omega)
        (by have := hrc0_N q₁; dsimp [c1, l] at *; omega) (by have := hrc0_N q₂; dsimp [r2, l] at *; omega)
        (by have := hrc0_N q₂; dsimp [c2, l] at *; omega)
        (hquad_disj hne (r1 + 1) (by dsimp [r1, l]; omega) (c1 + 1) (by dsimp [c1, l]; omega)
          (r2 + 1) (by dsimp [r2, l]; omega) (c2 + 1) (by dsimp [c2, l]; omega)))
        hv_b1 hv_b2
    · exact hsep2 (Relation.EqvGen.trans _ f2 _ (hL_on_other_outside hne.symm v h1L f2 hf2) h2s.symm)
    · exact hsep1 (Relation.EqvGen.trans _ f1 _ (hL_on_other_outside hne v h2L f1 hf1) h1s.symm)
    · -- Neither on `L q₁` nor `L q₂` (or if on one, already covered).
      by_cases hvL2 : v ∈ (L q₂).verts
      · exact hsep1 (Relation.EqvGen.trans _ f1 _ (hL_on_other_outside hne v hvL2 f1 hf1) h1s.symm)
      · -- Transfer `SameFaceSide (C_L q₁) (f_ctr q₁) f1` to `SameFaceSide (C_L q₂) (f_ctr q₁) f1`!
        have htrans : ∀ {a b : Fin NM.F}, NM.SameFaceSide (C_L q₁) a b →
            NM.SameFaceSide (C_L q₁) (f_ctr q₁) a → NM.SameFaceSide (C_L q₂) a b := by
          intro a b hab; induction hab with
          | refl _ => intro _; exact Relation.EqvGen.refl _
          | symm a b hab ih => intro hb; exact (ih (Relation.EqvGen.trans _ b _ hb hab.symm)).symm
          | trans a m b h1' h2' ih1 ih2 =>
            intro ha; exact Relation.EqvGen.trans _ m _ (ih1 ha) (ih2 (Relation.EqvGen.trans _ a _ ha h1'))
          | rel a b hab =>
            intro ha
            rcases hab with h | ⟨ht2, _⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl h)
            · refine Relation.EqvGen.rel _ _ (Or.inr ⟨ht2, fun hon2 => ?_⟩)
              obtain ⟨w, hwL2, hwa⟩ := honC_lab_q q₂ a hon2
              exact hsep1 (Relation.EqvGen.trans _ a _ (hL_on_other_outside hne w hwL2 a hwa) ha.symm)
        have hside2_1 : NM.SameFaceSide (C_L q₂) (f_ctr q₁) f1 := htrans h1s (Relation.EqvGen.refl _)
        have hside2_f12 : NM.SameFaceSide (C_L q₂) f1 f2 := hsame_v_CL q₂ v hvL2 f1 f2 hf1 hf2
        have hside2_ctr : NM.SameFaceSide (C_L q₂) (f_ctr q₁) (f_ctr q₂) :=
          Relation.EqvGen.trans _ f1 _ hside2_1 (Relation.EqvGen.trans _ f2 _ hside2_f12 h2s.symm)
        exact hsep2 (Relation.EqvGen.trans _ (f_ctr q₁) _ (hctr_on_other_outside hne.symm) hside2_ctr)
  -- Step 5: Pigeonhole on `Fin 3` vs `{w_id, φW F.n}`!
  have hgood_q : ∃ q : Fin 3, w_id ∉ ClosedDisk q ∧ φW F.n ∉ ClosedDisk q := by
    by_contra hall
    push Not at hall
    have hmem : ∀ q : Fin 3, w_id ∈ ClosedDisk q ∨ φW F.n ∈ ClosedDisk q := by
      intro q; by_cases h1 : w_id ∈ ClosedDisk q
      · exact Or.inl h1
      · exact Or.inr (hall q h1)
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 1)) h0 h1
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 1)) h0 h1
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 2)) h0 h2
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (1 : Fin 3) ≠ 2)) h1 h2
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (1 : Fin 3) ≠ 2)) h1 h2
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 2)) h0 h2
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 1)) h0 h1
    · exact Set.disjoint_left.mp (hdisk_disj (by decide : (0 : Fin 3) ≠ 1)) h0 h1
  obtain ⟨q, hno_wid, hno_φFn⟩ := hgood_q
  -- Step 6: Construct `SquareGridHit p Q F.n (u_ctr q)` and contradict `hno_hit`!
  let VL : Finset ℕ := (L q).verts.toFinset
  let G_off : Graph := residualGraph Q (Finset.range Q.n \ VL)
  let B : Finset ℕ := (Finset.range Q.n).filter fun v => v ∉ (L q).verts ∧ G_off.adj.Reachable (u_ctr q) v
  have hMh_q : (M_h q).IsModel (grid h h) Q := (hspec q).2.1
  have hctr_Mh : u_ctr q ∈ (M_h q).branchSet (gridVertex h c c) := by
    rw [(hspec q).2.2.2.1 c (by omega) c (by omega)]
    exact (hspec q).2.2.2.2.2.2.2.2.2.1
  have hctr_lt : u_ctr q < Q.n := hMh_q.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ hctr_Mh
  have hctr_notL : ∀ v ∈ (M_h q).branchSet (gridVertex h c c), v ∉ (L q).verts := by
    intro v hv hvL
    obtain ⟨k, hk⟩ := (L q).verts_mem_iff.mp hvL
    have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
    have hne : gridVertex h c c ≠ ringVert h 0 k.1 := fun hEq => by
      have ⟨h1, h2⟩ := gridVertex_inj (by omega) (by omega) hEq
      rcases hbd.2.2.2.2 with h0 | h0 | h0 | h0 <;> omega
    exact Set.disjoint_left.mp (hMh_q.2.2.2.2.1 _ (gridVertex_lt (by omega) (by omega)) _ (ringVert_lt (by omega) k.2) hne)
      hv ((L q).seg_in_branch k v hk)
  have hctr_in_B : u_ctr q ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hctr_lt, hctr_notL _ hctr_Mh, SimpleGraph.Reachable.refl _⟩
  have hB_sub : B ⊆ Finset.range Q.n := Finset.filter_subset _ _
  have hB_comp : IsComponentOff Q B VL := by
    refine ⟨Finset.disjoint_left.mpr fun v hvB hvVL => (Finset.mem_filter.mp hvB).2.1 (List.mem_toFinset.mp hvVL),
      { nonempty := ⟨⟨u_ctr q, hctr_in_B⟩⟩, preconnected := fun a b => ?_ }, fun u huB v hv_lt hvVL huvQ => ?_⟩
    · have hto : ∀ t : {v // v ∈ (B : Set ℕ)}, (Q.adj.induce (B : Set ℕ)).Reachable ⟨u_ctr q, hctr_in_B⟩ t := by
        intro t
        obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp t.2
        obtain ⟨w⟩ := hreach
        have hwalk_B : ∀ {s e : ℕ} (p_w : G_off.adj.Walk s e) (hsB : s ∈ B) (heB : e ∈ B),
            (Q.adj.induce (B : Set ℕ)).Reachable ⟨s, hsB⟩ ⟨e, heB⟩ := by
          intro s e p_w; induction p_w with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons s y e hsy rest ih =>
            intro hsB heB
            obtain ⟨hs_off, hy_off, hsyQ⟩ := residualGraph_adj_iff.mp hsy
            obtain ⟨hy_rng, hy_notVL⟩ := Finset.mem_sdiff.mp hy_off
            have hyB : y ∈ B := Finset.mem_filter.mpr
              ⟨hy_rng, fun h => hy_notVL (List.mem_toFinset.mpr h),
                (Finset.mem_filter.mp hsB).2.2.trans (SimpleGraph.Adj.reachable hsy)⟩
            exact (SimpleGraph.Adj.reachable (show (Q.adj.induce (B : Set ℕ)).Adj ⟨s, hsB⟩ ⟨y, hyB⟩ from hsyQ)).trans
              (ih hyB heB)
        exact hwalk_B w hctr_in_B t.2
      exact (hto a).symm.trans (hto b)
    · obtain ⟨hu_rng, hu_notL, hu_reach⟩ := Finset.mem_filter.mp huB
      have huv_off : G_off.adj.Adj u v := residualGraph_adj_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hu_rng, fun h => hu_notL (List.mem_toFinset.mp h)⟩,
         Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hvVL⟩, huvQ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, fun h => hvVL (List.mem_toFinset.mpr h),
        hu_reach.trans huv_off.reachable⟩
  -- Key: every `v ∈ B` has `φW v ∈ ClosedDisk q`, hence `v ∉ W'` and `φW v = v`!
  have hB_in_disk : ∀ v ∈ B, φW v ∈ ClosedDisk q ∧ v ∉ W' := by
    intro v hvB
    obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hvB
    obtain ⟨w_off⟩ := hreach
    have hlift_Goff' : ∀ {a b : ℕ} (p_w : G_off.adj.Walk a b), a ∉ (L q).verts →
        ∃ wQ : Q.adj.Walk a b, ∀ x ∈ wQ.support, x ∉ (L q).verts := by
      intro a b p_w; induction p_w with
      | nil =>
        intro ha; exact ⟨.nil, fun x hx => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ha⟩
      | @cons a y b hay rest ih =>
        intro ha
        obtain ⟨_, hy_off, hayQ⟩ := residualGraph_adj_iff.mp hay
        have hy_notL : y ∉ (L q).verts := fun h => (Finset.mem_sdiff.mp hy_off).2 (List.mem_toFinset.mpr h)
        obtain ⟨wQ, hwQ⟩ := ih hy_notL
        refine ⟨.cons hayQ wQ, fun x hx => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact hwQ x hx'
    obtain ⟨wQ, hwQ⟩ := hlift_Goff' w_off (hctr_notL _ hctr_Mh)
    have huc_big : u_ctr q ∈ M_big.branchSet (gridVertex N (r0 q + (c + 1)) (c0 q + (c + 1))) := by
      rw [← (hspec q).2.2.1 (c + 1) (by omega) (c + 1) (by omega)]
      exact (hspec q).2.2.2.2.2.2.2.2.2.1
    have huc_notW : u_ctr q ∉ W' := hclean q (c + 1) (by dsimp [l]; omega) (c + 1) (by dsimp [l]; omega) _ huc_big
    have hφ_uc : φW (u_ctr q) = u_ctr q := by simp [φW, huc_notW]
    obtain ⟨fv, hfv, hside⟩ := hlift_Qwalk q wQ hwQ (f_ctr q) (by rw [hφ_uc]; exact (hspec q).2.2.2.2.2.2.2.2.2.2.1)
    have hmem_disk : φW v ∈ ClosedDisk q := Or.inr ⟨fv, hfv, hside⟩
    have hv_notW : v ∉ W' := fun hvW => hno_wid (by simpa [φW, hvW] using hmem_disk)
    exact ⟨hmem_disk, hv_notW⟩
  have hB_center : ∀ v ∈ (M_h q).branchSet (gridVertex h c c), v ∈ B := by
    intro v hv
    obtain ⟨w⟩ := (hMh_q.2.2.2.1 _ (gridVertex_lt (by omega) (by omega))).preconnected ⟨u_ctr q, hctr_Mh⟩ ⟨v, hv⟩
    have hreach : G_off.adj.Reachable (u_ctr q) v := by
      let hom : (Q.adj.induce ((M_h q).branchSet (gridVertex h c c))) →g G_off.adj :=
        { toFun := Subtype.val
          map_rel' := fun {x y} hxy => residualGraph_adj_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hMh_q.2.2.1 _ (gridVertex_lt (by omega) (by omega)) x.1 x.2),
               fun h => hctr_notL x.1 x.2 (List.mem_toFinset.mp h)⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hMh_q.2.2.1 _ (gridVertex_lt (by omega) (by omega)) y.1 y.2),
               fun h => hctr_notL y.1 y.2 (List.mem_toFinset.mp h)⟩, hxy⟩ }
      exact ⟨w.map hom⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hMh_q.2.2.1 _ (gridVertex_lt (by omega) (by omega)) v hv),
      hctr_notL v hv, hreach⟩
  have hno_y : F.n ∉ B ∧ F.n ∉ (L q).verts := by
    refine ⟨fun hyB => hno_φFn (hB_in_disk F.n hyB).1, fun hyL => ?_⟩
    by_cases hyW : F.n ∈ W'
    · obtain ⟨k, hk⟩ := (L q).verts_mem_iff.mp hyL
      have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
      let rk := (ringCoord h 0 k.1).1; let ck := (ringCoord h 0 k.1).2
      have hy_big : F.n ∈ M_big.branchSet (gridVertex N (r0 q + (rk + 1)) (c0 q + (ck + 1))) := by
        rw [← (hspec q).2.2.1 (rk + 1) (by dsimp [rk, l]; omega) (ck + 1) (by dsimp [ck, l]; omega),
            ← (hspec q).2.2.2.1 rk (by dsimp [rk]; omega) ck (by dsimp [ck]; omega)]
        exact (L q).seg_in_branch k F.n hk
      exact hclean q (rk + 1) (by dsimp [rk, l]; omega) (ck + 1) (by dsimp [ck, l]; omega) F.n hy_big hyW
    · exact hno_φFn (by simp [φW, hyW]; exact Or.inl hyL)
  have hplanar : (residualGraph Q (B ∪ VL)).EmbedsIn 2 True := by
    refine embedsIn_sphere_of_realizing_nodeMap (residualGraph_isValid (suffixQuotient_isSimple F U).1 (B ∪ VL)) hNM hχ fun a b hab => ?_
    obtain ⟨ha, hb, habQ⟩ := residualGraph_adj_iff.mp hab
    have hnotW : ∀ t ∈ B ∪ VL, t ∉ W' := by
      intro t ht
      rcases Finset.mem_union.mp ht with htB | htVL
      · exact (hB_in_disk t htB).2
      · obtain ⟨k, hk⟩ := (L q).verts_mem_iff.mp (List.mem_toFinset.mp htVL)
        have hbd := ringCoord_bounds (h := h) (r := 0) (by omega) k.2
        let rk := (ringCoord h 0 k.1).1; let ck := (ringCoord h 0 k.1).2
        have ht_big : t ∈ M_big.branchSet (gridVertex N (r0 q + (rk + 1)) (c0 q + (ck + 1))) := by
          rw [← (hspec q).2.2.1 (rk + 1) (by dsimp [rk, l]; omega) (ck + 1) (by dsimp [ck, l]; omega),
              ← (hspec q).2.2.2.1 rk (by dsimp [rk]; omega) ck (by dsimp [ck]; omega)]
          exact (L q).seg_in_branch k t hk
        exact hclean q (rk + 1) (by dsimp [rk, l]; omega) (ck + 1) (by dsimp [ck, l]; omega) t ht_big
    have hφa : φW a = a := by simp [φW, hnotW a ha]
    have hφb : φW b = b := by simp [φW, hnotW b hb]
    have hne_φ : φW a ≠ φW b := by rw [hφa, hφb]; exact Q.adj.ne_of_adj habQ
    obtain ⟨z, hza, hzb⟩ := hNM_Q a b habQ hne_φ
    exact ⟨z, hφa ▸ hza, hφb ▸ hzb⟩
  exact hno_hit ⟨u_ctr q, ⟨{
    M := M_h q
    hM := hMh_q
    L := L q
    B := B
    hB_sub := hB_sub
    hB_comp := hB_comp
    hB_center := hB_center
    hx_center := hctr_Mh
    hno_y := hno_y
    hplanar := hplanar
  }⟩⟩

end

end MinorDecomp
