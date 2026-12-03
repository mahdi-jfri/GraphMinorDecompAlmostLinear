module

public import MinorDecomp.Rim.RimFits
public import MinorDecomp.Drivers.DecomposeContracts
import WordRAM.Module

/-!
# Theorem 9.1 Phases A and B (`rimPrep` and `rimPostWidth`)

Auxiliary Word-RAM phases and separation-logic block-merging lemmas for `MinorDecomp/Rim/RimModule.lean`:
- **Part 1:** structural, size, tank-conversion, and block-merging helpers.
- **Part 2 (Phase A, `rimPrep`):** builds `F₀ = rimAugGraph J Ω`, its incidence arrays and simple
  shadow `F₀_simp`, runs BFS from `outerHub J = J.n`, and computes the reverse-BFS ordering
  `(ord, pos, lastPos)` (`RevDistOrder`).
- **Part 3 (Phase B, `rimPostWidth`):** extracts `F_res = F₀[V_F]`, builds its simple shadow
  `F_simp`, runs `WidthTest` at `kDyn`, extends `D` to `D' = D.addVertexAll (freshHub J)`, and
  builds the flat `BagQuery` arrays for `rimQueryLabelled J Ω V_F`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Mso MinorDecomp.Dyn

/-! ## Part 1: Structural, size, and separation-logic helpers -/

private lemma rimAugGraph_connected_of_hyp {J : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses J Ω d b) {F₀_simp : Graph}
    (hFn : F₀_simp.n = (rimAugGraph J Ω).n) (hFadj : F₀_simp.adj = (rimAugGraph J Ω).adj) :
    F₀_simp.IsConnectedSet {v | v < F₀_simp.n} := by
  classical
  have hS : (Society.mk J Ω).IsValid := hH.1
  have hFn_eq : F₀_simp.n = J.n + 1 := by rw [hFn, rimAugGraph_n]
  have hhub_lt : outerHub J < F₀_simp.n := by unfold outerHub; wr_omega
  have hspoke : ∀ w ∈ Ω, F₀_simp.adj.Adj (outerHub J) w := by
    intro w hw
    rw [hFadj]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hw_lt : Ω[i]'hi < J.n := hS.2.2 _ (List.getElem_mem hi)
    have hidx : J.m + Ω.length + i < (rimAugGraph J Ω).m := by rw [rimAugGraph_m]; wr_omega
    have hedge : (rimAugGraph J Ω).edge ⟨J.m + Ω.length + i, hidx⟩ = (outerHub J, Ω[i]'hi) := by
      have h1 := rimAugGraph_edge_hub (J := J) (Ω := Ω) hi
      unfold outerHub; simpa [List.getD_eq_getElem _ 0 hi] using h1
    refine ⟨by unfold outerHub; wr_omega, (rimAugGraph J Ω).edge ⟨J.m + Ω.length + i, hidx⟩,
      List.getElem_mem hidx, ?_⟩
    rw [hedge]; exact Or.inl ⟨rfl, rfl⟩
  have hJ_to_F : ∀ u v, J.adj.Adj u v → F₀_simp.adj.Adj u v := by
    intro u v ⟨hne, e, he, hJ⟩
    rw [hFadj]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hidx : j < (rimAugGraph J Ω).m := by rw [rimAugGraph_m]; change j < J.m at hj; wr_omega
    refine ⟨hne, (rimAugGraph J Ω).edge ⟨j, hidx⟩, List.getElem_mem hidx, ?_⟩
    rw [rimAugGraph_edge_orig hj]; exact hJ
  have hreach_hub : ∀ v (hv : v < F₀_simp.n),
      (F₀_simp.adj.induce {x | x < F₀_simp.n}).Reachable ⟨outerHub J, hhub_lt⟩ ⟨v, hv⟩ := by
    intro v hv
    by_cases hvh : v = outerHub J
    · subst hvh; exact SimpleGraph.Reachable.refl _
    · have hv_lt : v < J.n := by unfold outerHub at hvh; wr_omega
      by_cases hvOm : v ∈ Ω
      · exact SimpleGraph.Adj.reachable (hspoke v hvOm)
      · let S_off : Set ℕ := {x | x < J.n ∧ x ∉ Ω}
        let U : Finset ℕ := (Finset.range J.n).filter fun x =>
          ∃ hx : x ∈ S_off, (J.adj.induce S_off).Reachable ⟨v, ⟨hv_lt, hvOm⟩⟩ ⟨x, hx⟩
        have hvU : v ∈ U := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hv_lt, ⟨hv_lt, hvOm⟩, SimpleGraph.Reachable.refl _⟩
        have hU_sub : U ⊆ Finset.range J.n \ Ω.toFinset := by
          intro x hx
          obtain ⟨hxr, hxS, _⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_sdiff.mpr ⟨hxr, by simp [hxS.2]⟩
        have hcard4 : 4 ≤ (J.openNbr U).card := hH.2.2.2.2.1 U ⟨v, hvU⟩ hU_sub
        have hne_nbr : (J.openNbr U).Nonempty := Finset.card_pos.mp (by wr_omega)
        obtain ⟨w, hw_nbr⟩ := hne_nbr
        obtain ⟨hw_lt, hw_notU, u, huU, huw⟩ := Graph.mem_openNbr.mp hw_nbr
        obtain ⟨_, huS, hvu_reach⟩ := Finset.mem_filter.mp huU
        have hwOm : w ∈ Ω := by
          by_contra hwNot
          apply hw_notU
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, ⟨hw_lt, hwNot⟩, ?_⟩
          exact hvu_reach.trans (SimpleGraph.Adj.reachable (show (J.adj.induce S_off).Adj ⟨u, huS⟩ ⟨w, ⟨hw_lt, hwNot⟩⟩ from huw))
        obtain ⟨p⟩ := hvu_reach
        let f : J.adj.induce S_off →g F₀_simp.adj.induce {x | x < F₀_simp.n} :=
          ⟨fun x => ⟨x.1, by show x.1 < F₀_simp.n; have := x.2.1; wr_omega⟩, fun h => hJ_to_F _ _ h⟩
        have hu_ltF : u < F₀_simp.n := by have := huS.1; wr_omega
        have hw_ltF : w < F₀_simp.n := by wr_omega
        have hp_vu : (F₀_simp.adj.induce {x | x < F₀_simp.n}).Reachable ⟨v, hv⟩ ⟨u, hu_ltF⟩ :=
          ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        have hp_uw : (F₀_simp.adj.induce {x | x < F₀_simp.n}).Reachable ⟨u, hu_ltF⟩ ⟨w, hw_ltF⟩ :=
          SimpleGraph.Adj.reachable (hJ_to_F u w huw)
        have hp_wh : (F₀_simp.adj.induce {x | x < F₀_simp.n}).Reachable ⟨w, hw_ltF⟩ ⟨outerHub J, hhub_lt⟩ :=
          SimpleGraph.Adj.reachable (hspoke w hwOm).symm
        exact (hp_vu.trans (hp_uw.trans hp_wh)).symm
  refine { nonempty := ⟨⟨outerHub J, hhub_lt⟩⟩, preconnected := fun a b => ?_ }
  exact (hreach_hub a.1 a.2).symm.trans (hreach_hub b.1 b.2)

public lemma sites_length_le_n {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  have h1 : S.sites.toFinset ⊆ Finset.range S.graph.n := by
    intro v hv
    exact Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hS.2.1, Finset.card_range] at h2
  exact h2

private lemma decompSize_addVertexAll_le (D : TreeDecomp) (v : ℕ) :
    decompSize (D.addVertexAll v) ≤ 2 * D.encode.length := by
  have hk : (D.addVertexAll v).k = D.k := by simp [TreeDecomp.addVertexAll, TreeDecomp.k]
  have hte : (D.addVertexAll v).treeEdges = D.treeEdges := rfl
  have hbag : bagTotalSize (D.addVertexAll v) = bagTotalSize D + D.k := by
    unfold bagTotalSize TreeDecomp.addVertexAll TreeDecomp.k
    simp only [List.map_map]
    induction D.bags with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons] at ih ⊢
      wr_omega
  have henc : D.encode.length = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := by
    unfold TreeDecomp.encode TreeDecomp.k bagTotalSize encLists encList
    rw [List.length_append, encPairs_length, List.length_cons, List.length_flatMap]
    have hsum : ∀ ls : List (List ℕ), (ls.map fun l => (l.length :: l).length).sum =
        ls.length + (ls.map List.length).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega
    rw [hsum D.bags]; wr_omega
  unfold decompSize
  rw [hk, hbag]
  wr_omega

public lemma rimQuery_isValid {J : Graph} {Ω : List ℕ} (hS : (Society.mk J Ω).IsValid)
    (V_F : Finset ℕ) : (rimQueryLabelled J Ω V_F).IsValid 7 4 := by
  classical
  have hF0_val := rimAugGraph_isValid hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [rimQueryLabelled, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, _, rfl⟩ | ⟨v, hv, rfl⟩
    · have hlt := hF0_val _ (List.getElem_mem j.2)
      rw [rimAugGraph_n] at hlt
      exact ⟨by change ((rimAugGraph J Ω).edges[j.1]'j.2).1 < J.n + 2; wr_omega,
             by change ((rimAugGraph J Ω).edges[j.1]'j.2).2 < J.n + 2; wr_omega⟩
    · exact ⟨by change freshHub J < J.n + 2; unfold freshHub; wr_omega,
             by change v < J.n + 2; wr_omega⟩
  · simp [rimQueryLabelled]
  · change ((survivingRimEdges J Ω V_F).map (fun j : Fin (rimAugGraph J Ω).m =>
        if j.1 < J.m then 0 else if j.1 < J.m + Ω.length then 1 else 2) ++
      List.replicate J.n 3).length =
      ((survivingRimEdges J Ω V_F).map (rimAugGraph J Ω).edge ++
      (List.range J.n).map fun v => (freshHub J, v)).length
    simp
  · intro c hc
    simp only [rimQueryLabelled, List.mem_map, List.mem_range] at hc
    obtain ⟨v, _, rfl⟩ := hc
    unfold rimQueryVLab; split_ifs <;> wr_omega
  · intro c hc
    simp only [rimQueryLabelled, List.mem_append, List.mem_map, List.mem_replicate] at hc
    rcases hc with ⟨j, _, rfl⟩ | ⟨_, rfl⟩
    · split_ifs <;> wr_omega
    · wr_omega

public lemma society_encode_get0 (S : Society) :
    S.encode[0]'(by rw [society_encode_length]; wr_omega) = S.graph.n := rfl

private lemma graph_encode_get0 (G : Graph) :
    G.encode[0]'(by rw [graph_encode_length]; wr_omega) = G.n := rfl

private lemma graph_encode_get1 (G : Graph) :
    G.encode[1]'(by rw [graph_encode_length]; wr_omega) = G.m := rfl

public lemma clearingSweepSpace_mono {c₀ n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    clearingSweepSpace c₀ n₁ m₁ ≤ clearingSweepSpace c₀ n₂ m₂ := by
  unfold clearingSweepSpace dynTotalSpace sweepMaxOps
  have hd : dynAmortizedCost c₀ (n₁ + 1) ≤ dynAmortizedCost c₀ (n₂ + 1) :=
    dynAmortizedCost_mono (by wr_omega)
  have h1 : c₀ * (n₁ + 1 + 1) ≤ c₀ * (n₂ + 1 + 1) := Nat.mul_le_mul_left c₀ (by wr_omega)
  have h2 : (2 * m₁ + 4 * n₁ + 2) * (dynAmortizedCost c₀ (n₁ + 1) + c₀ + 1) ≤
      (2 * m₂ + 4 * n₂ + 2) * (dynAmortizedCost c₀ (n₂ + 1) + c₀ + 1) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

public lemma clearingSweepCost_mono {c₀ n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    clearingSweepCost c₀ n₁ m₁ ≤ clearingSweepCost c₀ n₂ m₂ := by
  unfold clearingSweepCost
  have hd : dynAmortizedCost c₀ (n₁ + 1) ≤ dynAmortizedCost c₀ (n₂ + 1) :=
    dynAmortizedCost_mono (by wr_omega)
  have h1 : c₀ * (n₁ + 2) ≤ c₀ * (n₂ + 2) := Nat.mul_le_mul_left c₀ (by wr_omega)
  have h2 : (2 * m₁ + 4 * n₁ + 2) * (dynAmortizedCost c₀ (n₁ + 1) + c₀ + 260) ≤
      (2 * m₂ + 4 * n₂ + 2) * (dynAmortizedCost c₀ (n₂ + 1) + c₀ + 260) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

/-! ### Generic separation-logic tank, unpacking, and block-merging helpers -/

private lemma pure_mul_of_not {φ : Prop} (h : ¬ φ) (A : Assn) : ⌜φ⌝ * A = ⊥ := by
  rw [show φ = False from propext ⟨h, False.elim⟩, Assn.pure_false_mul]

private class PullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : PullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : PullFree a n Hs Hs'] :
    PullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private lemma se_pull_free_to_tank {w : ℕ} {P : Program} {ns : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : PullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w P ns l (c - (n : ℤ)) (Assn.tank a (n + 0) :: Hs') s Q) :
    SE w P ns l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a (n + 0) :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Nat.add_zero, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

private lemma tank_zero_eq_one {a : ℕ} : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

private lemma block_merge_sub2 {a m n : ℕ} (h : m ≤ n) :
    Assn.block a (1 + 1 + m) * Assn.block (a + 1 + 1 + m) (n - m) = Assn.block a (1 + 1 + n) := by
  rw [show a + 1 + 1 + m = a + (1 + 1 + m) by wr_omega, ← Assn.block_add, Nat.add_assoc, Nat.add_sub_of_le h]

private lemma block_merge_sub3 {a p m n : ℕ} (h : m ≤ n) :
    Assn.block a (1 + 1 + p + m) * Assn.block (a + 1 + 1 + p + m) (n - m) = Assn.block a (1 + 1 + p + n) := by
  rw [show a + 1 + 1 + p + m = a + (1 + 1 + p + m) by wr_omega, ← Assn.block_add, Nat.add_assoc, Nat.add_sub_of_le h]

private lemma finish_with_gc {A B : Assn} {c : ℤ} {a n : ℕ}
    (hAB : A ≤ B * Assn.free a n) (hc : 0 ≤ c) :
    $ c * A ≤ B * Assn.gc := by
  calc $ c * A ≤ $ c * (B * Assn.free a n) := Assn.mul_le_mul_of_le le_rfl hAB
    _ = B * (Assn.free a n * $ c) := by ac_rfl
    _ ≤ B * Assn.gc :=
        Assn.mul_le_mul_of_le le_rfl ((Assn.noDebt_free a n).mul (Assn.noDebt_credits hc))

private lemma simpleShadowAssn_unfold (h : ℕ) (G : Graph) :
    simpleShadowAssn h G =
      ⨆ (G_simp : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow G G_simp origE ∧ G_simp.m ≤ G.m⌝ *
        Assn.list h G_simp.encode *
        Assn.block (h + 1 + 1 + (G_simp.m + G_simp.m)) (G.m + G.m - (G_simp.m + G_simp.m)) *
        Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G_simp.m) (G.m - G_simp.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n := rfl

private lemma dists_unfold (h n : ℕ) (G : ℕ → List ℕ) (s : ℕ) :
    Assn.dists h n G s = ⨆ (D_bfs : List ℕ), ⌜BfsDist n G s D_bfs⌝ * Assn.list h D_bfs := rfl

private lemma incAssn_le_block {h : ℕ} {G : Graph} (hG : G.IsValid) :
    incAssn h (h + G.n + 1) (h + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  unfold incAssn
  rw [← adj_eq h (h + G.n + 1) G.n (incNbrList G)]
  have h1 : Assn.list h (offsets G.n (incNbrList G)) ≤ Assn.block h (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (h + G.n + 1) (targets G.n (incNbrList G)) ≤
      Assn.block (h + G.n + 1) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incNbrList hG)
  have h3 : Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (h + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
    Assn.list_le_block (length_targets_incEidList hG)
  calc Assn.list h (offsets G.n (incNbrList G)) *
        Assn.list (h + G.n + 1) (targets G.n (incNbrList G)) *
        Assn.list (h + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G))
      ≤ Assn.block h (G.n + 1) * Assn.block (h + G.n + 1) (G.m + G.m) *
          Assn.block (h + G.n + 1 + (G.m + G.m)) (G.m + G.m) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3
    _ = Assn.block h (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        have b1 := Assn.block_add h (G.n + 1) (G.m + G.m)
        have b2 := Assn.block_add h (G.n + 1 + (G.m + G.m)) (G.m + G.m)
        rw [show h + (G.n + 1) = h + G.n + 1 by wr_omega] at b1
        rw [show h + (G.n + 1 + (G.m + G.m)) = h + G.n + 1 + (G.m + G.m) by wr_omega] at b2
        rw [b2, b1]

public lemma pt_le_block1 (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

public lemma block_merge2 {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have hb := Assn.block_add a (b - a) (c - b)
  rw [show a + (b - a) = b by wr_omega, show b - a + (c - b) = c - a by wr_omega] at hb
  exact hb.symm

public lemma block_merge_len (a n m : ℕ) :
    Assn.block a n * Assn.block (a + n) m = Assn.block a (n + m) :=
  (Assn.block_add a n m).symm

public lemma block_merge_eq {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

public lemma block_merge_le {a b c n : ℕ} (hn : a + n = b) (hbc : b ≤ c) :
    Assn.block a n * Assn.block b (c - b) = Assn.block a (c - a) := by
  subst hn
  have hb := Assn.block_add a n (c - (a + n))
  rw [show n + (c - (a + n)) = c - a by wr_omega] at hb
  exact hb.symm

public lemma bagQueryOutAssn_of_exists {lv le nV nE : ℕ} {φ : Formula lv le 0 0 nV nE}
    {outAddr : ℕ} {L : LabelledGraph} {hit : ℕ}
    (hex : ∃ A : Assignment nV nE, φ.Satisfies L A) :
    bagQueryOutAssn φ outAddr L hit ≤
      ⨆ (A_mso : Assignment nV nE) (vLists : List (List ℕ)) (eLists : List (List ℕ)),
        ⌜hit = 1 ∧ φ.Satisfies L A_mso ∧ IsWitnessLists A_mso vLists eLists⌝ *
        Assn.list outAddr (encodeWitness vLists eLists) *
        Assn.block (outAddr + (encodeWitness vLists eLists).length)
          (witnessBound nV nE L.graph.n L.graph.m - (encodeWitness vLists eLists).length) := by
  unfold bagQueryOutAssn
  refine sup_le ?_ le_rfl
  have hnot : ¬ (hit = 0 ∧ ¬ ∃ A : Assignment nV nE, φ.Satisfies L A) := fun h => h.2 hex
  rw [pure_mul_of_not hnot]
  exact bot_le

/-! ## Part 2: Phase A (`rimPrep`) — augmented graph, simple shadow, BFS, reverse distance order -/

@[expose] public section

/-- Total workspace (in words) reserved by `rimPrep`. -/
def rimPrepSpace (nJ mJ omLen : ℕ) : ℕ :=
  let n0 := nJ + 1
  let m0 := mJ + 2 * omLen
  9 * n0 + 13 * m0 + 14

/-- Total credit budget (time bound) of `rimPrep`. -/
def rimPrepCost (nJ mJ omLen : ℕ) : ℕ :=
  let n0 := nJ + 1
  let m0 := mJ + 2 * omLen
  80 * mJ + 180 * omLen + 475 * n0 + 750 * m0 + 1240

/-- Phase A of Theorem 9.1: builds `F₀ = rimAugGraph J Ω`, its
simple shadow `F₀_simp` and adjacency arrays `(oS, nbS)`, runs BFS from `outerHub J = J.n`, and
produces the reverse-BFS ordering `(ord, lastPos)`. Writes the 7-word header
`(f0Ptr, oS, nbS, ordPtr, lastPosPtr, n0, m0)` at `h` and returns the bump-allocator end pointer. -/
wram_def rimPrep (buildAugP incP shadP bfsP revOrdP lastPosP : ℕ) (a, h) {
  nJ := mem[a]
  n0 := nJ + 1
  f0Ptr := h + 7
  hp1 := buildAugP(a, f0Ptr)
  m0 := mem[f0Ptr + 1]
  hp2 := incP(f0Ptr, hp1)
  oF0 := hp1
  nbF0 := hp1 + n0 + 1
  ebF0 := nbF0 + m0 + m0
  hp3 := shadP(oF0, nbF0, ebF0, n0, m0, hp2)
  hp4 := incP(hp2, hp3)
  oS := hp3
  nbS := hp3 + n0 + 1
  hp5 := bfsP(oS, nbS, n0, nJ, hp4)
  hp6 := revOrdP(hp4, n0, hp5)
  ordPtr := hp5 + n0 + 1
  posPtr := ordPtr + n0
  hp7 := lastPosP(oS, nbS, posPtr, n0, hp6)
  mem[h] := f0Ptr
  mem[h + 1] := oS
  mem[h + 2] := nbS
  mem[h + 3] := ordPtr
  mem[h + 4] := hp6
  mem[h + 5] := n0
  mem[h + 6] := m0
  return hp7
}

/-- Gap-block assertion bundling the non-live cells of `[h, endA)` produced by `rimPrep`. -/
def rimPrepGapAssn (h f0Ptr oS nbS ordPtr lastPosPtr endA : ℕ) (F₀ F₀_simp : Graph) : Assn :=
  (h ↦ f0Ptr) * (h + 1 ↦ oS) * (h + 2 ↦ nbS) * (h + 3 ↦ ordPtr) * (h + 4 ↦ lastPosPtr) *
  (h + 5 ↦ F₀.n) * (h + 6 ↦ F₀.m) *
  Assn.block (f0Ptr + F₀.encode.length) (oS - (f0Ptr + F₀.encode.length)) *
  Assn.block (nbS + 2 * F₀_simp.m) (ordPtr - (nbS + 2 * F₀_simp.m)) *
  Assn.block (ordPtr + F₀.n) (lastPosPtr - (ordPtr + F₀.n)) *
  ⌜f0Ptr = h + 7 ∧
    f0Ptr + F₀.encode.length ≤ oS ∧
    nbS = oS + F₀.n + 1 ∧
    nbS + 2 * F₀_simp.m ≤ ordPtr ∧
    ordPtr + F₀.n ≤ lastPosPtr ∧
    endA = lastPosPtr + F₀.n⌝

end

@[expose] public section

/-- Specification of Phase A (`rimPrep`). -/
def rimPrepSpec (w d b : ℕ) : Spec (Society × ℕ) where
  pre := fun (S, r) args => ⨆ (a : ℕ) (h : ℕ),
    ⌜args = [a, h] ∧
      RimHypotheses S.graph S.sites d b ∧
      a + S.encode.length < 2 ^ w ∧
      h + rimPrepSpace S.graph.n S.graph.m S.sites.length + r < 2 ^ w⌝ *
    Assn.list a S.encode *
    Assn.free h (rimPrepSpace S.graph.n S.graph.m S.sites.length + r) *
    $ ((rimPrepCost S.graph.n S.graph.m S.sites.length : ℕ) : ℤ)
  post := fun (S, r) args endA => ⨆ (a : ℕ) (h : ℕ) (f0Ptr : ℕ) (oS : ℕ) (nbS : ℕ)
      (ordPtr : ℕ) (lastPosPtr : ℕ) (F₀_simp : Graph) (ord : List ℕ) (pos : List ℕ) (lastPos : List ℕ),
    let F₀ := rimAugGraph S.graph S.sites
    ⌜args = [a, h] ∧
      h + 7 ≤ endA ∧ endA ≤ h + rimPrepSpace S.graph.n S.graph.m S.sites.length ∧
      F₀_simp.IsSimple ∧ F₀_simp.n = F₀.n ∧ F₀_simp.adj = F₀.adj ∧ F₀_simp.m ≤ F₀.m ∧
      RevDistOrder F₀_simp (outerHub S.graph) ord pos lastPos ∧
      f0Ptr + F₀.encode.length ≤ endA ∧
      oS + F₀.n + 1 ≤ endA ∧
      nbS + 2 * F₀_simp.m ≤ endA ∧
      ordPtr + F₀.n ≤ endA ∧
      lastPosPtr + F₀.n ≤ endA⌝ *
    Assn.list a S.encode *
    rimPrepGapAssn h f0Ptr oS nbS ordPtr lastPosPtr endA F₀ F₀_simp *
    Assn.list f0Ptr F₀.encode *
    Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
    Assn.list ordPtr ord *
    Assn.list lastPosPtr lastPos *
    Assn.free endA r

end

private lemma exists_split_add {A B : ℕ} (h : B ≤ A) : ∃ rem, A = B + rem :=
  ⟨A - B, (Nat.add_sub_of_le h).symm⟩

set_option maxHeartbeats 1200000 in
public theorem rimPrep_meets {w d b : ℕ} {P : Program}
    {f buildAugP incP shadP bfsP revOrdP lastPosP : ℕ}
    (hp : P.procs[f]? = some (rimPrep buildAugP incP shadP bfsP revOrdP lastPosP))
    (hAug : Meets w P buildAugP (buildRimAugSpec w))
    (hInc : 1 < 2 ^ w → Meets w P incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hShad : 1 < 2 ^ w → Meets w P shadP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hBfs : Meets w P bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hRev : Meets w P revOrdP (revDistOrderSpec w))
    (hLP : Meets w P lastPosP (computeLastPosSpec w)) :
    Meets w P f (rimPrepSpec w d b) := by
  sep_enter ⟨⟨J, Ω⟩, r⟩ with hH haF hhF
  have hS : (Society.mk J Ω).IsValid := hH.1
  have hOm4 : 4 ≤ Ω.length := hH.2.1
  have hF0_val : (rimAugGraph J Ω).IsValid := rimAugGraph_isValid hS
  have hF0_n : (rimAugGraph J Ω).n = J.n + 1 := rimAugGraph_n J Ω
  have hF0_m : (rimAugGraph J Ω).m = J.m + 2 * Ω.length := by rw [rimAugGraph_m]; wr_omega
  obtain ⟨F₀, hF0_def⟩ : ∃ F₀, rimAugGraph J Ω = F₀ := ⟨_, rfl⟩
  rw [hF0_def] at hF0_val hF0_n hF0_m
  have hF0_enc : F₀.encode.length = 2 + 2 * F₀.m := graph_encode_length F₀
  have hsp_def : rimPrepSpace J.n J.m Ω.length = 9 * (J.n + 1) + 13 * F₀.m + 14 := by
    unfold rimPrepSpace; rw [hF0_m]
  have hcost_def : rimPrepCost J.n J.m Ω.length = 80 * J.m + 180 * Ω.length + 475 * (J.n + 1) + 750 * F₀.m + 1240 := by
    unfold rimPrepCost; rw [hF0_m]
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hInc' := hInc hw1
  have hShad' := hShad hw1
  clear hInc hShad
  have ha0 : 0 < (Society.mk J Ω).encode.length := by rw [society_encode_length]; wr_omega
  -- `nJ := mem[a]; n0 := nJ + 1; f0Ptr := h + 7`
  sep_step
  rw [society_encode_get0 (Society.mk J Ω)] at hnJ; subst hnJ
  sep_step; sep_step
  -- Reserve 7 header cells (kept as one `Assn.free h 7` atom until the final stores)
  obtain ⟨rem1, hrem1⟩ := exists_split_add (A := rimPrepSpace J.n J.m Ω.length)
    (B := 7 + F₀.encode.length) (by wr_linarith only [hF0_n, hF0_enc, hsp_def])
  rw [show rimPrepSpace J.n J.m Ω.length + r = 7 + (F₀.encode.length + (rem1 + r)) by wr_linarith only [hrem1]]
  sep_apply Assn.free_add' h 7 (F₀.encode.length + (rem1 + r))
  -- 1. `hp1 := buildAugP(a, f0Ptr)`
  rw [← hF0_def] at hF0_enc ⊢
  sep_step from (Society.mk J Ω, rem1 + r)
  clear hAug
  rw [hF0_def] at hF0_enc hhp1 ⊢
  have hhp1_eq : hp1 = h + 7 + F₀.encode.length := hhp1
  rw [hhp1_eq]
  -- `m0 := mem[f0Ptr + 1]`
  have hf0_1 : 1 < F₀.encode.length := by wr_linarith only [hF0_enc]
  sep_step
  rw [graph_encode_get1 F₀] at hm0; subst hm0
  -- 2. `hp2 := incP(f0Ptr, hp1)` (takes `Assn.tank` with `r = 0`)
  wr_set sInc0 := F₀.n + 1 + (F₀.m + F₀.m) + (F₀.m + F₀.m)
  have hsInc0_def : sInc0 = F₀.n + 1 + 4 * F₀.m := by dsimp only [sInc0]; wr_linarith only
  obtain ⟨rem2, hrem2⟩ := exists_split_add (A := rem1) (B := sInc0)
    (by wr_linarith only [hrem1, hF0_n, hF0_enc, hsp_def, hsInc0_def])
  rw [show rem1 + r = sInc0 + (rem2 + r) by wr_linarith only [hrem2]]
  sep_apply Assn.free_add' (h + 7 + F₀.encode.length) sInc0 (rem2 + r)
  apply se_pull_free_to_tank (a := h + 7 + F₀.encode.length) (n := sInc0)
  have hinc0_g : h + 7 + 1 + 1 < 2 ^ w := by wr_linarith only [hhF, hsp_def, hF0_enc]
  have hinc0_h : h + 7 + F₀.encode.length + F₀.n + 1 + (F₀.m + F₀.m) + (F₀.m + F₀.m) < 2 ^ w := by
    wr_linarith only [hhF, hrem1, hrem2, hsInc0_def]
  sep_step from (F₀, 0)
  clear hinc0_g hinc0_h
  sep_apply tank_zero_eq_one
  have hhp2_eq : hp2 = h + 7 + F₀.encode.length + sInc0 := by
    rw [hhp2]; dsimp only [sInc0]; simp only [Nat.add_assoc]
  rw [hhp2_eq]
  -- `oF0 := hp1; nbF0 := hp1 + n0 + 1; ebF0 := nbF0 + m0 + m0`
  have hnbF0_w1 : h + 7 + F₀.encode.length + n0 < 2 ^ w := by wr_linarith only [hhF, hrem1, hrem2, hsInc0_def, hn0, hF0_n]
  have hnbF0_w2 : h + 7 + F₀.encode.length + n0 + 1 < 2 ^ w := by wr_linarith only [hhF, hrem1, hrem2, hsInc0_def, hn0, hF0_n]
  have hebF0_w1 : h + 7 + F₀.encode.length + n0 + 1 + F₀.m < 2 ^ w := by wr_linarith only [hhF, hrem1, hrem2, hsInc0_def, hn0, hF0_n]
  have hebF0_w2 : h + 7 + F₀.encode.length + n0 + 1 + F₀.m + F₀.m < 2 ^ w := by wr_linarith only [hhF, hrem1, hrem2, hsInc0_def, hn0, hF0_n]
  sep_step; sep_step; sep_step
  clear hnbF0_w1 hnbF0_w2 hebF0_w1 hebF0_w2
  have hnbF0_eq : nbF0 = h + 7 + F₀.encode.length + F₀.n + 1 := by
    rw [hnbF0, hn0, ← hF0_n]
  have hebF0_eq : ebF0 = h + 7 + F₀.encode.length + F₀.n + 1 + (F₀.m + F₀.m) := by
    rw [hebF0, hnbF0_eq]; wr_linarith only
  rw [hnbF0_eq, hebF0_eq]
  -- 3. `hp3 := shadP(oF0, nbF0, ebF0, n0, m0, hp2)` (takes `Assn.tank` with `r = 0`)
  wr_set sShad0 := 1 + 1 + (F₀.m + F₀.m) + F₀.m + F₀.n
  have hsShad0_def : sShad0 = 2 + 3 * F₀.m + F₀.n := by dsimp only [sShad0]; wr_linarith only
  obtain ⟨rem3, hrem3⟩ := exists_split_add (A := rem2) (B := sShad0)
    (by wr_linarith only [hrem1, hrem2, hF0_n, hF0_enc, hsp_def, hsInc0_def, hsShad0_def])
  rw [show rem2 + r = sShad0 + (rem3 + r) by wr_linarith only [hrem3]]
  sep_apply Assn.free_add' (h + 7 + F₀.encode.length + sInc0) sShad0 (rem3 + r)
  apply se_pull_free_to_tank (a := h + 7 + F₀.encode.length + sInc0) (n := sShad0)
  have hshad0_fit : h + 7 + F₀.encode.length + sInc0 + 1 + 1 + (F₀.m + F₀.m) + F₀.m + F₀.n < 2 ^ w := by
    wr_linarith only [hhF, hrem1, hrem2, hrem3, hsShad0_def]
  sep_step from (F₀, 0)
  clear hShad' hshad0_fit
  sep_apply tank_zero_eq_one
  have hhp3_eq : hp3 = h + 7 + F₀.encode.length + sInc0 + sShad0 := by
    rw [hhp3]; dsimp only [sShad0]; simp only [Nat.add_assoc]
  rw [hhp3_eq]
  -- Immediately fold `incAssn` of `F₀` into a block, and unpack `simpleShadowAssn`!
  sep_apply incAssn_le_block hF0_val
  sep_apply simpleShadowAssn_unfold (h + 7 + F₀.encode.length + sInc0) F₀
  have hSh0 : IsSimpleShadow F₀ G_simp origE := by assumption
  have hmSh0 : G_simp.m ≤ F₀.m := by assumption
  have hSh_n : G_simp.n = F₀.n := hSh0.1
  have hSh_s : G_simp.IsSimple := hSh0.2.1
  have hSh_adj : G_simp.adj = F₀.adj := hSh0.2.2.1
  -- 4. `hp4 := incP(hp2, hp3)` (takes `Assn.tank` with `r = 0`)
  have hG_val : G_simp.IsValid := hSh_s.1
  wr_set sIncS := G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m)
  have hsIncS_def : sIncS = G_simp.n + 1 + 4 * G_simp.m := by dsimp only [sIncS]; wr_linarith only
  have htot_le : 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + 6 * G_simp.n + 1 ≤
      rimPrepSpace J.n J.m Ω.length := by
    wr_linarith only [hF0_n, hF0_enc, hsp_def, hSh_n, hmSh0, hsInc0_def, hsShad0_def, hsIncS_def]
  obtain ⟨rem4, hrem4⟩ := exists_split_add (A := rem3) (B := sIncS)
    (by wr_linarith only [hrem1, hrem2, hrem3, htot_le])
  rw [show rem3 + r = sIncS + (rem4 + r) by wr_linarith only [hrem4]]
  sep_apply Assn.free_add' (h + 7 + F₀.encode.length + sInc0 + sShad0) sIncS (rem4 + r)
  apply se_pull_free_to_tank (a := h + 7 + F₀.encode.length + sInc0 + sShad0) (n := sIncS)
  have hincS_g : h + 7 + F₀.encode.length + sInc0 + 1 + 1 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hsShad0_def]
  have hincS_h : h + 7 + F₀.encode.length + sInc0 + sShad0 + G_simp.n + 1 + (G_simp.m + G_simp.m) +
      (G_simp.m + G_simp.m) < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hsIncS_def]
  sep_step from (G_simp, 0)
  clear hInc' hG_val hincS_g hincS_h
  sep_apply tank_zero_eq_one
  have hhp4_eq : hp4 = h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS := by
    rw [hhp4]; dsimp only [sIncS]; simp only [Nat.add_assoc]
  rw [hhp4_eq]
  -- Fold `simpleShadowAssn` of `F₀` into a block (1–2 atoms per `sep_apply`, exact syntactic match!)
  sep_apply Assn.list_le_block (show G_simp.encode.length = 1 + 1 + (G_simp.m + G_simp.m) by
    rw [graph_encode_length]; wr_linarith only)
  sep_apply Assn.list_le_block hSh0.2.2.2.1
  sep_apply block_merge_sub2 (a := h + 7 + F₀.encode.length + sInc0)
    (show G_simp.m + G_simp.m ≤ F₀.m + F₀.m by wr_linarith only [hmSh0])
  sep_apply block_merge_eq (a := h + 7 + F₀.encode.length + sInc0)
    (b := h + 7 + F₀.encode.length + sInc0 + 1 + 1 + (F₀.m + F₀.m))
    (n := 1 + 1 + (F₀.m + F₀.m)) (m := G_simp.m) (by wr_linarith only)
  sep_apply block_merge_sub3 (a := h + 7 + F₀.encode.length + sInc0) (p := F₀.m + F₀.m) hmSh0
  sep_apply block_merge_eq (a := h + 7 + F₀.encode.length + sInc0)
    (b := h + 7 + F₀.encode.length + sInc0 + 1 + 1 + (F₀.m + F₀.m) + F₀.m)
    (n := 1 + 1 + (F₀.m + F₀.m) + F₀.m) (m := F₀.n) (by wr_linarith only)
  -- Split `incAssn` of `G_simp` into `Assn.adj` + `ebS` block
  unfold incAssn
  have hebS_blk : Assn.list (h + 7 + F₀.encode.length + sInc0 + sShad0 + G_simp.n + 1 + (G_simp.m + G_simp.m))
      (targets G_simp.n (incEidList G_simp)) ≤
      Assn.block (h + 7 + F₀.encode.length + sInc0 + sShad0 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m) :=
    Assn.list_le_block (length_targets_incEidList hSh_s.1)
  sep_apply hebS_blk
  -- `oS := hp3; nbS := hp3 + n0 + 1`
  have hnbS_w1 : h + 7 + F₀.encode.length + sInc0 + sShad0 + n0 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hsIncS_def, hn0, hF0_n, hSh_n]
  have hnbS_w2 : h + 7 + F₀.encode.length + sInc0 + sShad0 + n0 + 1 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hsIncS_def, hn0, hF0_n, hSh_n]
  sep_step; sep_step
  clear hnbS_w1 hnbS_w2
  have hnbS_eq : nbS = h + 7 + F₀.encode.length + sInc0 + sShad0 + G_simp.n + 1 := by
    wr_linarith only [hnbS, hSh_n, hF0_n, hn0]
  rw [hnbS_eq]
  -- 5. `hp5 := bfsP(oS, nbS, n0, nJ, hp4)` (takes `Assn.tank` with `r = 0`)
  obtain ⟨rem5, hrem5⟩ := exists_split_add (A := rem4) (B := G_simp.n + G_simp.n)
    (by wr_linarith only [hrem1, hrem2, hrem3, hrem4, htot_le])
  rw [show rem4 + r = G_simp.n + G_simp.n + (rem5 + r) by wr_linarith only [hrem5]]
  sep_apply Assn.free_add' (h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS) (G_simp.n + G_simp.n) (rem5 + r)
  apply se_pull_free_to_tank (a := h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS) (n := G_simp.n + G_simp.n)
  have hGlt : ∀ u < G_simp.n, ∀ v ∈ incNbrList G_simp u, v < G_simp.n := fun _ _ _ hv =>
    incNbrList_lt hSh_s.1 hv
  have hstartS : start (incNbrList G_simp) G_simp.n = G_simp.m + G_simp.m :=
    start_incNbrList_eq hSh_s.1
  have hJn_ltS : J.n < G_simp.n := by wr_linarith only [hSh_n, hF0_n]
  have hbfs_fit : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n < 2 ^ w := by
    wr_linarith only [hhF, htot_le]
  sep_step from (G_simp.n, incNbrList G_simp, J.n, 0)
  clear hBfs hJn_ltS hbfs_fit
  sep_apply tank_zero_eq_one
  have hhp5_eq : hp5 = h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n := by
    wr_linarith only [hhp5]
  rw [hhp5_eq]
  -- Unpack `Assn.dists`!
  sep_apply dists_unfold (h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS) G_simp.n (incNbrList G_simp) J.n
  have hD_bfs : BfsDist G_simp.n (incNbrList G_simp) J.n D_bfs := by assumption
  have hConn : G_simp.IsConnectedSet {v | v < G_simp.n} :=
    rimAugGraph_connected_of_hyp hH (by rw [hF0_def]; exact hSh_n) (by rw [hF0_def]; exact hSh_adj)
  have hhub_ltS : outerHub J < G_simp.n := by unfold outerHub; wr_linarith only [hSh_n, hF0_n]
  have hD_props := bfsDist_of_connected hSh_s hConn hhub_ltS hD_bfs
  -- 6. `hp6 := revOrdP(hp4, n0, hp5)`
  obtain ⟨rem6, hrem6⟩ := exists_split_add (A := rem5) (B := G_simp.n + 1 + G_simp.n + G_simp.n)
    (by wr_linarith only [hrem1, hrem2, hrem3, hrem4, hrem5, htot_le])
  rw [show rem5 + r = G_simp.n + 1 + G_simp.n + G_simp.n + (rem6 + r) by wr_linarith only [hrem6]]
  have hD_len : D_bfs.length = G_simp.n := hD_bfs.1
  have hG_n_pos : 0 < G_simp.n := by wr_linarith only [hSh_n, hF0_n]
  have hD_lt : ∀ v < G_simp.n, D_bfs.getD v 0 < G_simp.n := hD_props.1
  have hrev_fit : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n < 2 ^ w := by wr_linarith only [hhF, htot_le]
  sep_step from (D_bfs, G_simp.n, rem6 + r)
  clear hRev hD_len hG_n_pos hD_lt hrev_fit
  have hhp6_eq : hp6 = h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n := by wr_linarith only [hhp6]
  rw [hhp6_eq]
  -- Fold `D_bfs` into a block!
  sep_apply Assn.list_le_block hD_bfs.1
  -- `ordPtr := hp5 + n0 + 1; posPtr := ordPtr + n0`
  have hord_w1 : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n + n0 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hn0, hF0_n, hSh_n]
  have hord_w2 : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n + n0 + 1 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hn0, hF0_n, hSh_n]
  have hpos_w : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n + n0 + 1 + n0 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hn0, hF0_n, hSh_n]
  sep_step; sep_step
  clear hord_w1 hord_w2 hpos_w
  have hordP_eq : ordPtr = h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 := by wr_linarith only [hordPtr, hSh_n, hF0_n, hn0]
  rw [hordP_eq]
  -- 7. `hp7 := lastPosP(oS, nbS, posPtr, n0, hp6)`
  have hOm_le : Ω.length ≤ J.n := sites_length_le_n hS
  have hJ_n_pos : 1 ≤ J.n := by wr_linarith only [hOm4, hOm_le]
  have hG_n_ge2 : 2 ≤ G_simp.n := by wr_linarith only [hJ_n_pos, hF0_n, hSh_n]
  have hpos_len : (revBucketScatter D_bfs G_simp.n G_simp.n).2.2.length = G_simp.n :=
    (revBucketScatter_inv D_bfs G_simp.n hD_props.1 G_simp.n le_rfl).2.2.1
  have hRDO_raw : RevDistOrder G_simp (outerHub J)
      (revBucketScatter D_bfs G_simp.n G_simp.n).2.1
      (revBucketScatter D_bfs G_simp.n G_simp.n).2.2
      (lastPosList (incNbrList G_simp) (revBucketScatter D_bfs G_simp.n G_simp.n).2.2 G_simp.n) :=
    revDistOrder_of_scatter hSh_s hConn hG_n_ge2 hhub_ltS hD_bfs
      (lastPosList_length _ _ _) (fun u hu => lastPosList_getD hu)
  obtain ⟨ord, hord_def⟩ : ∃ ord, (revBucketScatter D_bfs G_simp.n G_simp.n).2.1 = ord := ⟨_, rfl⟩
  obtain ⟨pos, hpos_def⟩ : ∃ pos, (revBucketScatter D_bfs G_simp.n G_simp.n).2.2 = pos := ⟨_, rfl⟩
  rw [hord_def, hpos_def] at hRDO_raw ⊢
  rw [hpos_def] at hpos_len
  clear hord_def hpos_def hD_bfs hD_props hConn hhub_ltS hSh0
  obtain ⟨rem7, hrem7⟩ := exists_split_add (A := rem6) (B := G_simp.n)
    (by wr_linarith only [hrem1, hrem2, hrem3, hrem4, hrem5, hrem6, htot_le])
  rw [show rem6 + r = G_simp.n + (rem7 + r) by wr_linarith only [hrem7]]
  have hlp_fit : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n + G_simp.n < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hlp_stfit : start (incNbrList G_simp) G_simp.n < 2 ^ w := by
    rw [hstartS]; wr_linarith only [hhF, htot_le, hsIncS_def]
  sep_step from (incNbrList G_simp, pos, G_simp.n, rem7 + r)
  clear hLP hGlt hlp_fit hlp_stfit
  have hhp7_eq : hp7 = h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n + G_simp.n := by wr_linarith only [hhp7]
  rw [hhp7_eq]
  -- Fold `pos` into a block and abstract `lastPos`!
  sep_apply Assn.list_le_block hpos_len
  obtain ⟨lastPos, hlp_def⟩ : ∃ lp, lastPosList (incNbrList G_simp) pos G_simp.n = lp := ⟨_, rfl⟩
  rw [hlp_def] at hRDO_raw ⊢
  clear hlp_def
  -- Pre-prove `< 2 ^ w` bounds cleanly (using `linarith only` so `omega`/`nlinarith` never blow up!)
  have hst_w1 : h + 1 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_w2 : h + 2 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_w3 : h + 3 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_w4 : h + 4 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_w5 : h + 5 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_w6 : h + 6 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_v0 : h + 7 < 2 ^ w := by wr_linarith only [hhF, htot_le]
  have hst_v1 : oS < 2 ^ w := by wr_linarith only [hhF, htot_le, hoS, hhp3_eq]
  have hst_v2 : h + 7 + F₀.encode.length + sInc0 + sShad0 + G_simp.n + 1 < 2 ^ w := by
    wr_linarith only [hhF, htot_le, hsIncS_def]
  have hst_v3 : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n + G_simp.n + 1 < 2 ^ w := by
    wr_linarith only [hhF, htot_le]
  have hst_v4 : h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n < 2 ^ w := by
    wr_linarith only [hhF, htot_le]
  have hst_v5 : n0 < 2 ^ w := by wr_linarith only [hhF, htot_le, hn0, hF0_n, hSh_n]
  have hst_v6 : F₀.m < 2 ^ w := by wr_linarith only [hhF, htot_le, hF0_enc]
  -- Unpack `Assn.free h 7` right before the 7 header stores
  have hhdr_split : Assn.free h 7 =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) * (h + 5 ↦ 0) * (h + 6 ↦ 0) := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    ac_rfl
  sep_apply hhdr_split
  -- Store 7-word header at `h .. h + 6`
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split trailing `Assn.free endA (rem7 + r)` into `Assn.free endA r * Assn.free (endA + r) rem7`
  rw [show rem7 + r = r + rem7 from Nat.add_comm rem7 r]
  sep_apply Assn.free_add' (h + 7 + F₀.encode.length + sInc0 + sShad0 + sIncS + G_simp.n + G_simp.n +
      G_simp.n + 1 + G_simp.n + G_simp.n + G_simp.n) r rem7
  sep_run
  rw [hF0_def]
  wr_set p0 := h + 7 + F₀.encode.length
  wr_set oS0 := p0 + sInc0 + sShad0
  wr_set nbS0 := oS0 + G_simp.n + 1
  wr_set ebS0 := nbS0 + (G_simp.m + G_simp.m)
  wr_set ordP0 := ebS0 + (G_simp.m + G_simp.m) + G_simp.n + G_simp.n + G_simp.n + 1
  wr_set lpP0 := ordP0 + G_simp.n + G_simp.n
  have hgap1 : Assn.block p0 sInc0 * Assn.block (p0 + sInc0) sShad0 =
      Assn.block p0 (oS0 - p0) := by
    rw [block_merge_len]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [oS0]; wr_linarith only)).symm
  have hgap2 : Assn.block ebS0 (G_simp.m + G_simp.m) *
      Assn.block (ebS0 + (G_simp.m + G_simp.m)) G_simp.n *
      Assn.block (ebS0 + (G_simp.m + G_simp.m) + G_simp.n) G_simp.n *
      Assn.block (ebS0 + (G_simp.m + G_simp.m) + G_simp.n + G_simp.n) (G_simp.n + 1) =
      Assn.block (nbS0 + 2 * G_simp.m) (ordP0 - (nbS0 + 2 * G_simp.m)) := by
    have h1 := block_merge_len ebS0 (G_simp.m + G_simp.m) G_simp.n
    have h2 := block_merge_len ebS0 (G_simp.m + G_simp.m + G_simp.n) G_simp.n
    have h3 := block_merge_len ebS0 (G_simp.m + G_simp.m + G_simp.n + G_simp.n) (G_simp.n + 1)
    rw [show ebS0 + (G_simp.m + G_simp.m + G_simp.n) = ebS0 + (G_simp.m + G_simp.m) + G_simp.n by wr_linarith only] at h2
    rw [show ebS0 + (G_simp.m + G_simp.m + G_simp.n + G_simp.n) =
        ebS0 + (G_simp.m + G_simp.m) + G_simp.n + G_simp.n by wr_linarith only] at h3
    rw [h1, h2, h3, show ebS0 = nbS0 + 2 * G_simp.m by dsimp only [ebS0]; wr_linarith only]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [ordP0, ebS0]; wr_linarith only)).symm
  have hgap3 : Assn.block (ordP0 + G_simp.n) G_simp.n =
      Assn.block (ordP0 + F₀.n) (lpP0 - (ordP0 + F₀.n)) := by
    rw [hSh_n]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [lpP0]; wr_linarith only [hSh_n])).symm
  have hoS_eq : oS = oS0 := hoS
  have hn0_eq : n0 = F₀.n := by wr_linarith only [hn0, hF0_n]
  have hord_raw : oS0 + sIncS + G_simp.n + G_simp.n + G_simp.n + 1 = ordP0 := by
    dsimp only [ordP0, ebS0, nbS0, sIncS]; wr_linarith only
  have hlp_raw : ordP0 + G_simp.n + G_simp.n = lpP0 := rfl
  have hend_raw : oS0 + sIncS + G_simp.n + G_simp.n + G_simp.n + 1 + G_simp.n + G_simp.n + G_simp.n = lpP0 + F₀.n := by
    rw [hord_raw, hlp_raw, hSh_n]
  have hgapP : h + 7 = h + 7 ∧ h + 7 + F₀.encode.length ≤ oS0 ∧ nbS0 = oS0 + F₀.n + 1 ∧
      nbS0 + 2 * G_simp.m ≤ ordP0 ∧ ordP0 + F₀.n ≤ lpP0 ∧ lpP0 + F₀.n = lpP0 + F₀.n := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp only [oS0, p0]; wr_linarith only
    · dsimp only [nbS0]; rw [hSh_n]
    · dsimp only [ordP0, ebS0]; wr_linarith only
    · dsimp only [lpP0]; wr_linarith only [hSh_n]
  have hfold_gap :
      (h ↦ h + 7) * (h + 1 ↦ oS0) * (h + 2 ↦ nbS0) * (h + 3 ↦ ordP0) * (h + 4 ↦ lpP0) *
      (h + 5 ↦ F₀.n) * (h + 6 ↦ F₀.m) *
      Assn.block p0 (oS0 - p0) *
      Assn.block (nbS0 + 2 * G_simp.m) (ordP0 - (nbS0 + 2 * G_simp.m)) *
      Assn.block (ordP0 + F₀.n) (lpP0 - (ordP0 + F₀.n)) =
      rimPrepGapAssn h (h + 7) oS0 nbS0 ordP0 lpP0 (lpP0 + F₀.n) F₀ G_simp := by
    unfold rimPrepGapAssn
    rw [Assn.pure_of_holds hgapP, mul_one]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of h (Assn.le_iSup_of (h + 7)
    (Assn.le_iSup_of oS0 (Assn.le_iSup_of nbS0 (Assn.le_iSup_of ordP0
      (Assn.le_iSup_of lpP0 (Assn.le_iSup_of G_simp (Assn.le_iSup_of ord
        (Assn.le_iSup_of pos (Assn.le_iSup_of lastPos le_rfl))))))))))) le_rfl)
  rw [hend_raw]
  have hfacts :
      [a, h] = [a, h] ∧
      h + 7 ≤ lpP0 + F₀.n ∧ lpP0 + F₀.n ≤ h + rimPrepSpace J.n J.m Ω.length ∧
      G_simp.IsSimple ∧ G_simp.n = F₀.n ∧ G_simp.adj = F₀.adj ∧ G_simp.m ≤ F₀.m ∧
      RevDistOrder G_simp (outerHub J) ord pos lastPos ∧
      h + 7 + F₀.encode.length ≤ lpP0 + F₀.n ∧
      oS0 + F₀.n + 1 ≤ lpP0 + F₀.n ∧
      nbS0 + 2 * G_simp.m ≤ lpP0 + F₀.n ∧
      ordP0 + F₀.n ≤ lpP0 + F₀.n ∧
      lpP0 + F₀.n ≤ lpP0 + F₀.n := by
    refine ⟨rfl, ?_, ?_, hSh_s, hSh_n, hSh_adj, hmSh0, hRDO_raw, ?_, ?_, ?_, ?_, le_rfl⟩
    · dsimp only [lpP0, ordP0, ebS0, nbS0, oS0, p0]; wr_linarith only
    · dsimp only [lpP0, ordP0, ebS0, nbS0, oS0, p0]; wr_linarith only [htot_le, hsIncS_def, hSh_n]
    · dsimp only [lpP0, ordP0, ebS0, nbS0, oS0, p0]; wr_linarith only
    · dsimp only [lpP0, ordP0, ebS0, nbS0]; wr_linarith only [hSh_n]
    · dsimp only [lpP0, ordP0, ebS0]; wr_linarith only
    · dsimp only [lpP0]; wr_linarith only [hSh_n]
  rw [Assn.pure_of_holds hfacts, one_mul]
  refine finish_with_gc (a := lpP0 + F₀.n + r) (n := rem7) ?_ ?_
  · refine le_of_eq ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have hnb_raw : oS0 + sIncS = ebS0 + (G_simp.m + G_simp.m) := by
      dsimp only [ebS0, nbS0, sIncS]; wr_linarith only
    have hord_raw2 : oS0 + sIncS + G_simp.n + G_simp.n + G_simp.n + 1 = ordP0 := hord_raw
    have hlp_raw2 : oS0 + sIncS + G_simp.n + G_simp.n + G_simp.n + 1 + G_simp.n + G_simp.n = lpP0 := by
      rw [hord_raw, hlp_raw]
    rw [hoS_eq, hn0_eq, hoF0, hlp_raw2, hord_raw2, hnb_raw,
        ← hfold_gap, ← hgap1, ← hgap2, ← hgap3,
        show Assn.adj oS0 nbS0 G_simp.n (incNbrList G_simp) = Assn.adj oS0 nbS0 F₀.n (incNbrList G_simp) by rw [hSh_n],
        show Assn.block (ordP0 + F₀.n) G_simp.n = Assn.block (ordP0 + G_simp.n) G_simp.n by rw [hSh_n]]
    dsimp only [sInc0, sShad0]
    ac_rfl
  · have hsInc0_z : (sInc0 : ℤ) = (F₀.n : ℤ) + 1 + 4 * (F₀.m : ℤ) := by exact_mod_cast hsInc0_def
    have hsShad0_z : (sShad0 : ℤ) = 2 + 3 * (F₀.m : ℤ) + (F₀.n : ℤ) := by exact_mod_cast hsShad0_def
    have hsIncS_z : (sIncS : ℤ) = (G_simp.n : ℤ) + 1 + 4 * (G_simp.m : ℤ) := by exact_mod_cast hsIncS_def
    have hFn_z : (F₀.n : ℤ) = (J.n : ℤ) + 1 := by exact_mod_cast hF0_n
    have hShn_z : (G_simp.n : ℤ) = (F₀.n : ℤ) := by exact_mod_cast hSh_n
    have hShm_z : (G_simp.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hmSh0
    have hst_z : (start (incNbrList G_simp) G_simp.n : ℤ) = 2 * (G_simp.m : ℤ) := by
      have : start (incNbrList G_simp) G_simp.n = 2 * G_simp.m := by rw [hstartS]; wr_linarith only
      exact_mod_cast this
    have hcost_z : (rimPrepCost J.n J.m Ω.length : ℤ) =
        80 * (J.m : ℤ) + 180 * (Ω.length : ℤ) + 475 * ((J.n : ℤ) + 1) + 750 * (F₀.m : ℤ) + 1240 := by
      exact_mod_cast hcost_def
    unfold incBuildCost simpleShadowCost bfsCost
    push_cast
    wr_linarith only [hsInc0_z, hsShad0_z, hsIncS_z, hFn_z, hShn_z, hShm_z, hst_z, hcost_z]

/-! ## Part 3: Phase B (`rimPostWidth`) — residual shadow, `WidthTest`, `extendTreeDecomp`, `buildRimQuery` -/

@[expose] public section

/-- Workspace (in words) reserved by `rimPostWidth` given `wtB = C_wt k_dyn * (4 * N + 2)`. -/
def rimPostWidthSpace (nJ m0 wtB : ℕ) : ℕ :=
  7 * nJ + 13 * m0 + 4 * wtB + 27

/-- Credit budget (time bound) of `rimPostWidth`. -/
def rimPostWidthCost (nJ m0 omLen wtB : ℕ) : ℕ :=
  330 * nJ + 870 * m0 + 200 * omLen + 121 * wtB + 1300

/-- Phase B of Theorem 9.1: extracts `F_res`, builds its simple shadow `F_simp`,
runs `WidthTest` at `kDyn`, extends the returned decomposition `D` to `D' = D.addVertexAll (J.n + 1)`,
and builds the flat `BagQuery` arrays for `rimQueryLabelled J Ω V_F`. Writes the 9-word header
`(kBags, boAddr, beAddr, teAddr, mSurv, eAddr, vlAddr, elAddr, origAddr)` at `h` and returns
the bump-allocator end pointer. -/
wram_def rimPostWidth (extResP incP shadP wtP extTdP buildQP : ℕ)
    (a, f0Ptr, oS, nbS, alivePtr, kDyn, h) {
  n0 := mem[f0Ptr]
  m0 := mem[f0Ptr + 1]
  fResPtr := h + 9
  fResLen := extResP(f0Ptr, alivePtr, fResPtr)
  hp10 := fResPtr + 2 + m0 + m0
  mRes := mem[fResPtr + 1]
  hp11 := incP(fResPtr, hp10)
  oR := hp10
  nbR := hp10 + n0 + 1
  ebR := nbR + mRes + mRes
  hp12 := shadP(oR, nbR, ebR, n0, mRes, hp11)
  mSimp := mem[hp11 + 1]
  fSimpLen := 2 + mSimp + mSimp
  hp13 := wtP(kDyn, hp11, fSimpLen, hp12)
  tdEncPtr := mem[hp12]
  tdEncLen := mem[hp12 + 1]
  hp14 := extTdP(tdEncPtr, tdEncLen, n0, hp13)
  kBags := mem[hp13]
  boAddr := mem[hp13 + 1]
  beAddr := mem[hp13 + 2]
  teAddr := mem[hp13 + 3]
  hp15 := buildQP(a, f0Ptr, oS, nbS, alivePtr, hp14)
  mSurv := mem[hp14]
  eAddr := mem[hp14 + 1]
  vlAddr := mem[hp14 + 2]
  elAddr := mem[hp14 + 3]
  origAddr := mem[hp14 + 4]
  mem[h] := kBags
  mem[h + 1] := boAddr
  mem[h + 2] := beAddr
  mem[h + 3] := teAddr
  mem[h + 4] := mSurv
  mem[h + 5] := eAddr
  mem[h + 6] := vlAddr
  mem[h + 7] := elAddr
  mem[h + 8] := origAddr
  return hp15
}

/-- Named argument bundle for `rimPostWidth`. -/
structure PostWidthArg where
  S : Society
  F₀_simp : Graph
  alive : List ℕ
  kDyn : ℕ
  r : ℕ

/-- Gap-block assertion bundling the non-live cells of `[h, endB)` produced by `rimPostWidth`. -/
def rimPostWidthGapAssn (h kBags boAddr beAddr teAddr mSurv eAddr vlAddr elAddr origAddr endB : ℕ)
    (L : LabelledGraph) (D' : TreeDecomp) : Assn :=
  (h ↦ kBags) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
  (h + 4 ↦ mSurv) * (h + 5 ↦ eAddr) * (h + 6 ↦ vlAddr) * (h + 7 ↦ elAddr) * (h + 8 ↦ origAddr) *
  Assn.block (h + 9) (boAddr - (h + 9)) *
  Assn.block (boAddr + (D'.k + 1)) (beAddr - (boAddr + (D'.k + 1))) *
  Assn.block (beAddr + bagTotalSize D') (teAddr - (beAddr + bagTotalSize D')) *
  Assn.block (teAddr + 2 * D'.treeEdges.length) (eAddr - (teAddr + 2 * D'.treeEdges.length)) *
  Assn.block (eAddr + 2 * L.graph.m) (vlAddr - (eAddr + 2 * L.graph.m)) *
  Assn.block (vlAddr + L.graph.n) (elAddr - (vlAddr + L.graph.n)) *
  Assn.block (elAddr + L.graph.m) (origAddr - (elAddr + L.graph.m)) *
  Assn.block (origAddr + mSurv) (endB - (origAddr + mSurv)) *
  ⌜h + 9 ≤ boAddr ∧
    boAddr + (D'.k + 1) ≤ beAddr ∧
    beAddr + bagTotalSize D' ≤ teAddr ∧
    teAddr + 2 * D'.treeEdges.length ≤ eAddr ∧
    eAddr + 2 * L.graph.m ≤ vlAddr ∧
    vlAddr + L.graph.n ≤ elAddr ∧
    elAddr + L.graph.m ≤ origAddr ∧
    origAddr + mSurv ≤ endB⌝

end

@[expose] public section

/-- Specification of Phase B (`rimPostWidth`). -/
noncomputable def rimPostWidthSpec (w : ℕ) (C_wt : ℕ → ℕ) : Spec PostWidthArg where
  pre := fun x args => ⨆ (a : ℕ) (f0Ptr : ℕ) (oS : ℕ) (nbS : ℕ) (alivePtr : ℕ) (h : ℕ),
    let J := x.S.graph
    let Ω := x.S.sites
    let F₀ := rimAugGraph J Ω
    let V_F := aliveFinset x.alive F₀.n
    let wtB := C_wt x.kDyn * (4 * x.S.size + 2)
    ⌜args = [a, f0Ptr, oS, nbS, alivePtr, x.kDyn, h] ∧
      x.S.IsValid ∧
      x.F₀_simp.IsSimple ∧ x.F₀_simp.n = F₀.n ∧ x.F₀_simp.adj = F₀.adj ∧ x.F₀_simp.m ≤ F₀.m ∧
      x.alive.length = F₀.n ∧
      (∀ v < F₀.n, x.alive.getD v 0 = 0 ∨ x.alive.getD v 0 = 1) ∧
      (∀ F_simp : Graph, F_simp.n = F₀.n → F_simp.IsValid →
        F_simp.adj = (residualGraph F₀ V_F).adj →
        ∃ D : TreeDecomp, D.IsTreeDecomposition F_simp ∧ D.WidthAtMost x.kDyn) ∧
      a + x.S.encode.length < 2 ^ w ∧
      f0Ptr + F₀.encode.length < 2 ^ w ∧
      oS + F₀.n + 1 < 2 ^ w ∧
      nbS + 2 * x.F₀_simp.m < 2 ^ w ∧
      alivePtr + F₀.n < 2 ^ w ∧
      x.kDyn < 2 ^ w ∧
      h + rimPostWidthSpace J.n F₀.m wtB + x.r < 2 ^ w ∧
      2 * x.F₀_simp.m + 1 < 2 ^ w ∧
      6 < 2 ^ w⌝ *
    Assn.list a x.S.encode *
    Assn.list f0Ptr F₀.encode *
    Assn.adj oS nbS F₀.n (incNbrList x.F₀_simp) *
    Assn.list alivePtr x.alive *
    Assn.free h (rimPostWidthSpace J.n F₀.m wtB + x.r) *
    $ ((rimPostWidthCost J.n F₀.m Ω.length wtB : ℕ) : ℤ)
  post := fun x args endB => ⨆ (a : ℕ) (f0Ptr : ℕ) (oS : ℕ) (nbS : ℕ) (alivePtr : ℕ) (h : ℕ)
      (boAddr : ℕ) (beAddr : ℕ) (teAddr : ℕ) (eAddr : ℕ) (vlAddr : ℕ) (elAddr : ℕ) (origAddr : ℕ)
      (D' : TreeDecomp),
    let J := x.S.graph
    let Ω := x.S.sites
    let F₀ := rimAugGraph J Ω
    let V_F := aliveFinset x.alive F₀.n
    let L := rimQueryLabelled J Ω V_F
    let surv := survivingRimEdges J Ω V_F
    let wtB := C_wt x.kDyn * (4 * x.S.size + 2)
    ⌜args = [a, f0Ptr, oS, nbS, alivePtr, x.kDyn, h] ∧
      h + 9 ≤ endB ∧ endB ≤ h + rimPostWidthSpace J.n F₀.m wtB ∧
      D'.IsTreeDecomposition L.graph ∧
      Mso.WidthAtMost D' (widthTestBound x.kDyn) ∧
      bagQueryInputSize L D' ≤ 5 * x.S.size + 2 * wtB + 5 ∧
      surv.length ≤ F₀.m ∧ L.graph.m = surv.length + J.n ∧
      boAddr + (D'.k + 1) ≤ endB ∧
      beAddr + bagTotalSize D' ≤ endB ∧
      teAddr + 2 * D'.treeEdges.length ≤ endB ∧
      eAddr + 2 * L.graph.m ≤ endB ∧
      vlAddr + L.graph.n ≤ endB ∧
      elAddr + L.graph.m ≤ endB ∧
      origAddr + surv.length ≤ endB⌝ *
    Assn.list a x.S.encode *
    Assn.list f0Ptr F₀.encode *
    Assn.adj oS nbS F₀.n (incNbrList x.F₀_simp) *
    Assn.list alivePtr x.alive *
    rimPostWidthGapAssn h D'.k boAddr beAddr teAddr surv.length eAddr vlAddr elAddr origAddr endB L D' *
    bagQueryInputAssn eAddr vlAddr elAddr boAddr beAddr teAddr L D' *
    Assn.list origAddr (surv.map Fin.val) *
    Assn.free endB x.r

end

set_option maxHeartbeats 1200000 in
public theorem rimPostWidth_meets {w : ℕ} {C_wt : ℕ → ℕ} {P : Program}
    {f extResP incP shadP wtP extTdP buildQP : ℕ}
    (hp : P.procs[f]? = some (rimPostWidth extResP incP shadP wtP extTdP buildQP))
    (hExt : Meets w P extResP (extractResidualSpec w))
    (hInc : 1 < 2 ^ w → Meets w P incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hShad : 1 < 2 ^ w → Meets w P shadP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hWt : Meets w P wtP (widthTestSpec w C_wt))
    (hTd : Meets w P extTdP (extendTreeDecompSpec w))
    (hBQ : Meets w P buildQP (buildRimQuerySpec w)) :
    Meets w P f (rimPostWidthSpec w C_wt) := by
  sep_enter ⟨⟨J, Ω⟩, F₀_simp, alive, kDyn, r⟩ with hS hSh_s hSh_n hSh_adj hSh_m hal_len hal_bin htw_cert
    haF hf0F hoSF hnbSF halF hkF hhF hm2F hw6
  have hF0_val : (rimAugGraph J Ω).IsValid := rimAugGraph_isValid hS
  have hF0_n : (rimAugGraph J Ω).n = J.n + 1 := rimAugGraph_n J Ω
  have hF0_m : (rimAugGraph J Ω).m = J.m + 2 * Ω.length := by rw [rimAugGraph_m]; wr_omega
  have hOm_le : Ω.length ≤ J.n := sites_length_le_n hS
  have hN_def : (Society.mk J Ω).size = J.n + J.m := rfl
  -- Abstract `F₀`, `V_F`, `F_res`, `wtB` as opaque variables so kernel `whnf` never unfolds them!
  obtain ⟨F₀, hF0_def⟩ : ∃ F₀, rimAugGraph J Ω = F₀ := ⟨_, rfl⟩
  rw [hF0_def] at hF0_val hF0_n hF0_m hSh_n hSh_adj hSh_m hal_len hal_bin htw_cert hf0F hoSF halF hhF ⊢
  obtain ⟨V_F, hVF_def⟩ : ∃ V_F, aliveFinset alive F₀.n = V_F := ⟨_, rfl⟩
  rw [hVF_def] at htw_cert
  have hFres_val : (residualGraph F₀ V_F).IsValid := residualGraph_isValid hF0_val V_F
  have hFres_n : (residualGraph F₀ V_F).n = F₀.n := rfl
  have hFres_m_le : (residualGraph F₀ V_F).m ≤ F₀.m := List.length_filter_le _ _
  obtain ⟨F_res, hFres_def⟩ : ∃ F_res, residualGraph F₀ V_F = F_res := ⟨_, rfl⟩
  rw [hFres_def] at hFres_val hFres_n hFres_m_le htw_cert
  wr_set wtB := C_wt kDyn * (4 * (Society.mk J Ω).size + 2)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hInc' := hInc hw1
  have hShad' := hShad hw1
  clear hInc hShad
  have hF0m_le : F₀.m ≤ 3 * (Society.mk J Ω).size := by wr_omega
  have hFres_enc : F_res.encode.length = 2 + 2 * F_res.m := graph_encode_length F_res
  have hsp_def : rimPostWidthSpace J.n F₀.m wtB = 7 * J.n + 13 * F₀.m + 4 * wtB + 27 := rfl
  have hcost_def : rimPostWidthCost J.n F₀.m Ω.length wtB =
      330 * J.n + 870 * F₀.m + 200 * Ω.length + 121 * wtB + 1300 := rfl
  -- `n0 := mem[f0Ptr]; m0 := mem[f0Ptr + 1]; fResPtr := h + 9`
  have hf0_0 : 0 < F₀.encode.length := by rw [graph_encode_length]; wr_omega
  have hf0_1 : 1 < F₀.encode.length := by rw [graph_encode_length]; wr_omega
  sep_step; rw [graph_encode_get0 F₀] at hn0; subst hn0
  sep_step; rw [graph_encode_get1 F₀] at hm0; subst hm0
  sep_step
  -- Reserve 9 header cells (kept as one `Assn.free h 9` atom until the final stores)
  obtain ⟨sp1, hsp1⟩ := exists_split_add (A := rimPostWidthSpace J.n F₀.m wtB) (B := 9)
    (by wr_linarith only [hsp_def])
  rw [show rimPostWidthSpace J.n F₀.m wtB + r = 9 + (sp1 + r) by wr_linarith only [hsp1]]
  sep_apply Assn.free_add' h 9 (sp1 + r)
  -- 1. `fResLen := extResP(f0Ptr, alivePtr, fResPtr)`
  obtain ⟨rem10, hrem10⟩ := exists_split_add (A := sp1) (B := 2 + 2 * F₀.m)
    (by wr_linarith only [hsp1, hsp_def])
  rw [show sp1 + r = 2 + 2 * F₀.m + (rem10 + r) by wr_linarith only [hrem10]]
  sep_step from (F₀, alive, rem10 + r)
  clear hExt
  rw [hVF_def, hFres_def] at hfResLen ⊢
  have hFres_enc_le : F_res.encode.length ≤ 2 + 2 * F₀.m := by wr_linarith only [hFres_enc, hFres_m_le]
  -- `hp10 := fResPtr + 2 + m0 + m0; mRes := mem[fResPtr + 1]`
  sep_step
  have hhp10_eq : hp10 = h + 9 + (2 + 2 * F₀.m) := by wr_linarith only [hhp10]
  rw [hhp10_eq]
  have hfres_1 : 1 < F_res.encode.length := by wr_linarith only [hFres_enc]
  sep_step; rw [graph_encode_get1 F_res] at hmRes; subst hmRes
  -- 2. `hp11 := incP(fResPtr, hp10)` (takes `Assn.tank` with `r = 0`)
  wr_set sIncR := F_res.n + 1 + (F_res.m + F_res.m) + (F_res.m + F_res.m)
  have hsIncR_def : sIncR = F_res.n + 1 + 4 * F_res.m := by dsimp only [sIncR]; wr_linarith only
  obtain ⟨rem11, hrem11⟩ := exists_split_add (A := rem10) (B := sIncR)
    (by wr_linarith only [hsp1, hrem10, hsp_def, hsIncR_def, hFres_n, hFres_m_le, hF0_n])
  rw [show rem10 + r = sIncR + (rem11 + r) by wr_linarith only [hrem11]]
  sep_apply Assn.free_add' (h + 9 + (2 + 2 * F₀.m)) sIncR (rem11 + r)
  apply se_pull_free_to_tank (a := h + 9 + (2 + 2 * F₀.m)) (n := sIncR)
  have hincR_g : h + 9 + 1 + 1 < 2 ^ w := by wr_linarith only [hhF, hsp_def]
  have hincR_h : h + 9 + (2 + 2 * F₀.m) + F_res.n + 1 + (F_res.m + F_res.m) + (F_res.m + F_res.m) < 2 ^ w := by
    wr_linarith only [hhF, hsp1, hrem10, hrem11, hsIncR_def]
  sep_step from (F_res, 0)
  clear hInc' hincR_g hincR_h
  sep_apply tank_zero_eq_one
  have hhp11_eq : hp11 = h + 9 + (2 + 2 * F₀.m) + sIncR := by
    rw [hhp11]; dsimp only [sIncR]; simp only [Nat.add_assoc]
  rw [hhp11_eq]
  -- Fold `F_res.encode` + its pad into `Assn.block (h + 9) (2 + 2 * F₀.m)`
  have hfres_blk : Assn.list (h + 9) F_res.encode *
      Assn.block (h + 9 + F_res.encode.length) (2 + 2 * F₀.m - F_res.encode.length) ≤
      Assn.block (h + 9) (2 + 2 * F₀.m) := by
    calc _ ≤ Assn.block (h + 9) F_res.encode.length *
          Assn.block (h + 9 + F_res.encode.length) (2 + 2 * F₀.m - F_res.encode.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block (h + 9) (2 + 2 * F₀.m) := by
        rw [block_merge_len, Nat.add_sub_of_le hFres_enc_le]
  sep_apply hfres_blk
  -- `oR := hp10; nbR := hp10 + n0 + 1; ebR := nbR + mRes + mRes`
  have hnbR_w1 : h + 9 + (2 + 2 * F₀.m) + F₀.n < 2 ^ w := by wr_linarith only [hhF, hsp1, hrem10, hrem11, hsIncR_def, hFres_n]
  have hnbR_w2 : h + 9 + (2 + 2 * F₀.m) + F₀.n + 1 < 2 ^ w := by wr_linarith only [hhF, hsp1, hrem10, hrem11, hsIncR_def, hFres_n]
  have hebR_w1 : h + 9 + (2 + 2 * F₀.m) + F₀.n + 1 + F_res.m < 2 ^ w := by wr_linarith only [hhF, hsp1, hrem10, hrem11, hsIncR_def, hFres_n]
  have hebR_w2 : h + 9 + (2 + 2 * F₀.m) + F₀.n + 1 + F_res.m + F_res.m < 2 ^ w := by wr_linarith only [hhF, hsp1, hrem10, hrem11, hsIncR_def, hFres_n]
  sep_step; sep_step; sep_step
  clear hnbR_w1 hnbR_w2 hebR_w1 hebR_w2
  have hnbR_eq : nbR = h + 9 + (2 + 2 * F₀.m) + F_res.n + 1 := by wr_linarith only [hnbR, hFres_n]
  have hebR_eq : ebR = h + 9 + (2 + 2 * F₀.m) + F_res.n + 1 + (F_res.m + F_res.m) := by wr_linarith only [hebR, hnbR_eq]
  rw [hnbR_eq, hebR_eq]
  -- 3. `hp12 := shadP(oR, nbR, ebR, n0, mRes, hp11)` (takes `Assn.tank` with `r = 0`)
  wr_set sShadR := 1 + 1 + (F_res.m + F_res.m) + F_res.m + F_res.n
  have hsShadR_def : sShadR = 2 + 3 * F_res.m + F_res.n := by dsimp only [sShadR]; wr_linarith only
  obtain ⟨rem12, hrem12⟩ := exists_split_add (A := rem11) (B := sShadR)
    (by wr_linarith only [hsp1, hrem10, hrem11, hsp_def, hsIncR_def, hsShadR_def, hFres_n, hFres_m_le, hF0_n])
  rw [show rem11 + r = sShadR + (rem12 + r) by wr_linarith only [hrem12]]
  sep_apply Assn.free_add' (h + 9 + (2 + 2 * F₀.m) + sIncR) sShadR (rem12 + r)
  apply se_pull_free_to_tank (a := h + 9 + (2 + 2 * F₀.m) + sIncR) (n := sShadR)
  have hshadR_fit : h + 9 + (2 + 2 * F₀.m) + sIncR + 1 + 1 + (F_res.m + F_res.m) + F_res.m + F_res.n < 2 ^ w := by
    wr_linarith only [hhF, hsp1, hrem10, hrem11, hrem12, hsShadR_def]
  sep_step from (F_res, 0)
  clear hShad' hshadR_fit
  sep_apply tank_zero_eq_one
  have hhp12_eq : hp12 = h + 9 + (2 + 2 * F₀.m) + sIncR + sShadR := by
    rw [hhp12]; dsimp only [sShadR]; simp only [Nat.add_assoc]
  rw [hhp12_eq]
  -- Fold `incAssn` of `F_res` and unpack `simpleShadowAssn` of `F_res`
  sep_apply incAssn_le_block hFres_val
  sep_apply simpleShadowAssn_unfold (h + 9 + (2 + 2 * F₀.m) + sIncR) F_res
  have hShR : IsSimpleShadow F_res G_simp origE := by assumption
  have hmShR : G_simp.m ≤ F_res.m := by assumption
  have hSimp_n : G_simp.n = F₀.n := hShR.1.trans hFres_n
  have hSimp_s : G_simp.IsSimple := hShR.2.1
  have hSimp_adj : G_simp.adj = F_res.adj := hShR.2.2.1
  have hSimp_enc : G_simp.encode.length = 2 + 2 * G_simp.m := graph_encode_length G_simp
  have hSimp_sz : G_simp.size + 1 ≤ 4 * (Society.mk J Ω).size + 2 := by
    unfold Graph.size; wr_linarith only [hSimp_n, hF0_n, hmShR, hFres_m_le, hF0m_le, hN_def]
  have hwt_budget_le : C_wt kDyn * (G_simp.size + 1) ≤ wtB :=
    Nat.mul_le_mul_left (C_wt kDyn) hSimp_sz
  -- `mSimp := mem[hp11 + 1]; fSimpLen := 2 + mSimp + mSimp`
  have hfsimp_1 : 1 < G_simp.encode.length := by wr_linarith only [hSimp_enc]
  sep_step; rw [graph_encode_get1 G_simp] at hmSimp; subst hmSimp
  sep_step
  have hfsimpL_eq : fSimpLen = G_simp.encode.length := by wr_linarith only [hfSimpLen, hSimp_enc]
  rw [hfsimpL_eq]
  -- 4. `hp13 := wtP(kDyn, hp11, fSimpLen, hp12)`
  wr_set wtUsed := C_wt kDyn * (G_simp.size + 1)
  obtain ⟨rem13, hrem13⟩ := exists_split_add (A := rem12) (B := wtUsed)
    (by wr_linarith only [hsp1, hrem10, hrem11, hrem12, hsp_def, hsIncR_def, hsShadR_def, hFres_n, hFres_m_le, hF0_n, hwt_budget_le])
  rw [show rem12 + r = wtUsed + (rem13 + r) by wr_linarith only [hrem13]]
  have hwt_a_fit : h + 9 + (2 + 2 * F₀.m) + sIncR + G_simp.encode.length < 2 ^ w := by
    wr_linarith only [hhF, hsp1, hrem10, hrem11, hrem12, hsShadR_def, hSimp_enc, hmShR]
  have hwt_h_fit : h + 9 + (2 + 2 * F₀.m) + sIncR + sShadR + wtUsed + (rem13 + r) < 2 ^ w := by
    wr_linarith only [hhF, hsp1, hrem10, hrem11, hrem12, hrem13]
  sep_step from (kDyn, G_simp, rem13 + r)
  clear hWt hwt_a_fit hwt_h_fit
  -- Rule out `res = none` using `htw_cert`!
  have hres_wt : WidthTestResult G_simp kDyn res := by assumption
  have hres_some : ∃ D : TreeDecomp, res = some D := by
    cases res with
    | none =>
      exfalso
      obtain ⟨D_cert, hD_cert, hDw_cert⟩ := htw_cert G_simp hSimp_n hSimp_s.1 hSimp_adj
      obtain ⟨t, ht⟩ := hres_wt D_cert hD_cert
      have := hDw_cert t
      wr_omega
    | some D => exact ⟨D, rfl⟩
  obtain ⟨D, rfl⟩ := hres_some
  dsimp only [WidthTestResult, widthTestWords] at hres_wt ⊢
  obtain ⟨hD_td, hD_w⟩ := hres_wt
  -- Fold `simpleShadowAssn` of `F_res` into a block (1–2 atoms per `sep_apply`, exact syntactic match!)
  sep_apply Assn.list_le_block (show G_simp.encode.length = 1 + 1 + (G_simp.m + G_simp.m) by
    rw [graph_encode_length]; wr_linarith only)
  sep_apply Assn.list_le_block hShR.2.2.2.1
  sep_apply block_merge_sub2 (a := h + 9 + (2 + 2 * F₀.m) + sIncR)
    (show G_simp.m + G_simp.m ≤ F_res.m + F_res.m by wr_linarith only [hmShR])
  sep_apply block_merge_eq (a := h + 9 + (2 + 2 * F₀.m) + sIncR)
    (b := h + 9 + (2 + 2 * F₀.m) + sIncR + 1 + 1 + (F_res.m + F_res.m))
    (n := 1 + 1 + (F_res.m + F_res.m)) (m := G_simp.m) (by wr_linarith only)
  sep_apply block_merge_sub3 (a := h + 9 + (2 + 2 * F₀.m) + sIncR) (p := F_res.m + F_res.m) hmShR
  sep_apply block_merge_eq (a := h + 9 + (2 + 2 * F₀.m) + sIncR)
    (b := h + 9 + (2 + 2 * F₀.m) + sIncR + 1 + 1 + (F_res.m + F_res.m) + F_res.m)
    (n := 1 + 1 + (F_res.m + F_res.m) + F_res.m) (m := F_res.n) (by wr_linarith only)
  -- `tdEncPtr := mem[hp12]; tdEncLen := mem[hp12 + 1]`
  sep_step; sep_step
  have hwtW_len : (widthTestWords (some D)).length = D.encode.length := rfl
  have hwt_p_ge : h + 9 + (2 + 2 * F₀.m) + sIncR + sShadR + 2 ≤ p := by assumption
  have hwt_p_le : p + (widthTestWords (some D)).length ≤ hp13 := by assumption
  have hwt_hp_le : hp13 ≤ h + 9 + (2 + 2 * F₀.m) + sIncR + sShadR + wtUsed := by assumption
  have hD_enc_le : D.encode.length ≤ wtB := by
    wr_linarith only [hwt_budget_le, hwtW_len, hwt_p_ge, hwt_p_le, hwt_hp_le]
  -- 5. `hp14 := extTdP(tdEncPtr, tdEncLen, n0, hp13)`
  wr_set sTd := extendTDSpace D.encode.length
  have hsTd_def : sTd = 4 + 3 * D.encode.length := rfl
  obtain ⟨rem14, hrem14⟩ := exists_split_add (A := rem13) (B := sTd)
    (by wr_linarith only [hsp1, hrem10, hrem11, hrem12, hrem13, hsp_def, hsIncR_def, hsShadR_def, hsTd_def, hFres_n, hFres_m_le, hF0_n, hwt_budget_le, hD_enc_le])
  rw [show rem13 + r = sTd + (rem14 + r) by wr_linarith only [hrem14]]
  sep_step from (D, F₀.n, rem14 + r)
  clear hTd
  have hhp14_eq : hp14 = hp13 + sTd := by assumption
  rw [hhp14_eq]
  -- Fold `[hp12, hp13)` (`WidthTest` output) into `Assn.block hp12 (hp13 - hp12)` (1–2 atoms per `sep_apply`!)
  wr_set hp12_0 := h + 9 + (2 + 2 * F₀.m) + sIncR + sShadR
  sep_apply pt_le_block1 hp12_0 p
  sep_apply pt_le_block1 (hp12_0 + 1) D.encode.length
  sep_apply Assn.list_le_block (a := p) (l := D.encode) rfl
  sep_apply block_merge_len hp12_0 1 1
  sep_apply block_merge_le (a := hp12_0) (b := hp12_0 + 2) (c := p) (n := 1 + 1) (by wr_omega) (by wr_omega)
  sep_apply block_merge_eq (a := hp12_0) (b := p) (n := p - hp12_0) (m := D.encode.length) (by wr_omega)
  sep_apply block_merge_le (a := hp12_0) (b := p + D.encode.length) (c := hp13)
    (n := p - hp12_0 + D.encode.length) (by wr_omega) (by wr_omega)
  -- `kBags := mem[hp13]; boAddr := mem[hp13 + 1]; beAddr := mem[hp13 + 2]; teAddr := mem[hp13 + 3]`
  sep_step; sep_step; sep_step; sep_step
  -- 6. `hp15 := buildQP(a, f0Ptr, oS, nbS, alivePtr, hp14)`
  wr_set sBQ := buildRimQuerySpace J Ω
  have hsBQ_eq : sBQ = 7 + 4 * F₀.m + 5 * J.n := by unfold sBQ buildRimQuerySpace; rw [hF0_def]
  obtain ⟨rem15, hrem15⟩ := exists_split_add (A := rem14) (B := sBQ)
    (by wr_linarith only [hsp1, hrem10, hrem11, hrem12, hrem13, hrem14, hsp_def, hsIncR_def, hsShadR_def, hsTd_def, hsBQ_eq, hFres_n, hFres_m_le, hF0_n, hwt_budget_le, hD_enc_le])
  rw [show rem14 + r = sBQ + (rem15 + r) by wr_linarith only [hrem15]]
  sep_apply (show Assn.list f0Ptr F₀.encode = Assn.list f0Ptr (rimAugGraph J Ω).encode by rw [hF0_def])
  sep_apply (show Assn.adj oS nbS F₀.n (incNbrList F₀_simp) = Assn.adj oS nbS (rimAugGraph J Ω).n (incNbrList F₀_simp) by rw [hF0_def])
  have hSh_n_raw : F₀_simp.n = (rimAugGraph J Ω).n := by rw [hF0_def]; exact hSh_n
  have hSh_adj_raw : F₀_simp.adj = (rimAugGraph J Ω).adj := by rw [hF0_def]; exact hSh_adj
  have hal_len_raw : alive.length = (rimAugGraph J Ω).n := by rw [hF0_def]; exact hal_len
  have hal_bin_raw : ∀ v < (rimAugGraph J Ω).n, alive.getD v 0 = 0 ∨ alive.getD v 0 = 1 := by
    rw [hF0_def]; exact hal_bin
  have hf0F_raw : f0Ptr + (rimAugGraph J Ω).encode.length < 2 ^ w := by rw [hF0_def]; exact hf0F
  have hoSF_raw : oS + (rimAugGraph J Ω).n + 1 < 2 ^ w := by rw [hF0_def]; exact hoSF
  have halF_raw : alivePtr + (rimAugGraph J Ω).n < 2 ^ w := by rw [hF0_def]; exact halF
  sep_step from (⟨Society.mk J Ω, F₀_simp, alive, rem15 + r⟩ : BuildQueryArg)
  clear hBQ hSh_n_raw hSh_adj_raw hal_len_raw hal_bin_raw hf0F_raw hoSF_raw halF_raw
  have hhp15_eq : hp15 = hp13 + sTd + sBQ := by assumption
  rw [hhp15_eq]
  -- Abstract `D'`, `L`, `surv` as opaque variables right away!
  have hD'_td_w := extendTreeDecomp_isValid hS (by rw [hF0_def]; exact hSimp_n) (by rw [hSimp_adj, ← hFres_def, ← hVF_def, ← hF0_def]) hD_td hD_w
  obtain ⟨hD'_td, hD'_w⟩ := hD'_td_w
  have hD'_eq : D.addVertexAll F₀.n = D.addVertexAll (freshHub J) := by rw [hF0_n]; rfl
  have hD'_k_le : (D.addVertexAll (freshHub J)).k + 1 ≤ D.encode.length := by rw [← hD'_eq]; assumption
  have hD'_bag_le : bagTotalSize (D.addVertexAll (freshHub J)) ≤ D.encode.length := by rw [← hD'_eq]; assumption
  have hD'_te_le : 2 * (D.addVertexAll (freshHub J)).treeEdges.length ≤ D.encode.length := by rw [← hD'_eq]; assumption
  have hsurv_le : (survivingRimEdges J Ω V_F).length ≤ F₀.m := by rw [← hVF_def, ← hF0_def]; assumption
  have hLm_eq : (rimQueryLabelled J Ω V_F).graph.m = (survivingRimEdges J Ω V_F).length + J.n := by
    rw [← hVF_def, ← hF0_def]; assumption
  have hds_raw : decompSize (D.addVertexAll (freshHub J)) ≤ 2 * D.encode.length :=
    decompSize_addVertexAll_le D (freshHub J)
  have hLn_raw : (rimQueryLabelled J Ω V_F).graph.n = J.n + 2 := rfl
  obtain ⟨D', hD'_def⟩ : ∃ D', D.addVertexAll (freshHub J) = D' := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L, rimQueryLabelled J Ω V_F = L := ⟨_, rfl⟩
  obtain ⟨mSurv, hmSurv_def⟩ : ∃ mSurv, (survivingRimEdges J Ω V_F).length = mSurv := ⟨_, rfl⟩
  obtain ⟨survVals, hsurvVals_def⟩ : ∃ sv, List.map Fin.val (survivingRimEdges J Ω V_F) = sv := ⟨_, rfl⟩
  have hVF_raw : aliveFinset alive (rimAugGraph J Ω).n = V_F := by rw [hF0_def]; exact hVF_def
  have hF0_m_raw : (rimAugGraph J Ω).m = F₀.m := congrArg Graph.m hF0_def
  sep_apply (show Assn.list f0Ptr (rimAugGraph J Ω).encode = Assn.list f0Ptr F₀.encode by rw [hF0_def])
  sep_apply (show Assn.adj oS nbS (rimAugGraph J Ω).n (incNbrList F₀_simp) = Assn.adj oS nbS F₀.n (incNbrList F₀_simp) by rw [hF0_def])
  rw [hVF_raw] at hD'_td ⊢
  rw [hmSurv_def] at hsurv_le hLm_eq ⊢
  rw [hsurvVals_def]
  rw [hF0_m_raw]
  rw [hD'_eq]
  rw [hD'_def] at hD'_td hD'_w hD'_k_le hD'_bag_le hD'_te_le hds_raw ⊢
  rw [hL_def] at hD'_td hLm_eq hLn_raw ⊢
  -- `mSurv := mem[hp14]; eAddr := mem[hp14 + 1]; vlAddr := mem[hp14 + 2]; elAddr := mem[hp14 + 3]; origAddr := mem[hp14 + 4]`
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Pre-prove `< 2 ^ w` bounds for the 9 header stores so `sep_step` never falls back to `nlinarith`
  have hpw_tot : hp13 + sTd + sBQ ≤ h + rimPostWidthSpace J.n F₀.m wtB := by
    dsimp only [hp12_0] at hwt_hp_le
    wr_linarith only [hwt_hp_le, hsp1, hrem10, hrem11, hrem12, hrem13, hrem14, hrem15]
  have hpw_c7 : 7 < 2 ^ w := by wr_linarith only [hhF, hsp_def]
  have hpw_c8 : 8 < 2 ^ w := by wr_linarith only [hhF, hsp_def]
  have hpw_w1 : h + 1 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w2 : h + 2 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w3 : h + 3 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w4 : h + 4 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w5 : h + 5 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w6 : h + 6 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w7 : h + 7 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_w8 : h + 8 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsp_def]
  have hpw_v0 : D'.k < 2 ^ w := by dsimp only [sTd, extendTDSpace] at hpw_tot; wr_linarith only [hhF, hpw_tot, hD'_k_le]
  have hpw_v1 : hp13 + 4 < 2 ^ w := by dsimp only [sTd, extendTDSpace] at hpw_tot; wr_linarith only [hhF, hpw_tot]
  have hpw_v2 : hp13 + 4 + D.encode.length < 2 ^ w := by dsimp only [sTd, extendTDSpace] at hpw_tot; wr_linarith only [hhF, hpw_tot]
  have hpw_v3 : hp13 + 4 + D.encode.length + D.encode.length < 2 ^ w := by dsimp only [sTd, extendTDSpace] at hpw_tot; wr_linarith only [hhF, hpw_tot]
  have hpw_v4 : mSurv < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsBQ_eq, hsurv_le]
  have hpw_v5 : hp13 + sTd + 5 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsBQ_eq]
  have hpw_v6 : hp13 + sTd + 5 + (F₀.m + J.n) + (F₀.m + J.n) < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsBQ_eq]
  have hpw_v7 : hp13 + sTd + 5 + (F₀.m + J.n) + (F₀.m + J.n) + J.n + 2 < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsBQ_eq]
  have hpw_v8 : hp13 + sTd + 5 + (F₀.m + J.n) + (F₀.m + J.n) + J.n + 2 + (F₀.m + J.n) < 2 ^ w := by wr_linarith only [hhF, hpw_tot, hsBQ_eq]
  -- Unpack `Assn.free h 9` right before the 9 header stores
  have hhdr_split : Assn.free h 9 =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) *
      (h + 5 ↦ 0) * (h + 6 ↦ 0) * (h + 7 ↦ 0) * (h + 8 ↦ 0) := by
    simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc]
    ac_rfl
  sep_apply hhdr_split
  -- Store 9-word header at `h .. h + 8`
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Split trailing `Assn.free hp15 (rem15 + r)` into `Assn.free hp15 r * Assn.free _ rem15`
  rw [show rem15 + r = r + rem15 from Nat.add_comm rem15 r]
  sep_apply Assn.free_add' (hp13 + sTd + sBQ) r rem15
  sep_run
  have hF0_enc_raw : (rimAugGraph J Ω).encode = F₀.encode := congrArg Graph.encode hF0_def
  have hF0_n_raw : (rimAugGraph J Ω).n = F₀.n := congrArg Graph.n hF0_def
  rw [hVF_raw, hmSurv_def, hsurvVals_def, hF0_m_raw, hF0_n_raw, hF0_enc_raw, hL_def]
  wr_set boA := hp13 + 4
  wr_set beA := boA + D.encode.length
  wr_set teA := beA + D.encode.length
  wr_set mMax := F₀.m + J.n
  wr_set eA := hp13 + sTd + 5
  wr_set vlA := eA + mMax + mMax
  wr_set elA := vlA + J.n + 2
  wr_set origA := elA + mMax
  have hhdrTd : (hp13 ↦ D'.k) * (hp13 + 1 ↦ boA) * (hp13 + 2 ↦ beA) * (hp13 + 3 ↦ teA) ≤
      Assn.block hp13 4 := by
    calc
      (hp13 ↦ D'.k) * (hp13 + 1 ↦ boA) * (hp13 + 2 ↦ beA) * (hp13 + 3 ↦ teA)
        ≤ Assn.block hp13 1 * Assn.block (hp13 + 1) 1 * Assn.block (hp13 + 2) 1 * Assn.block (hp13 + 3) 1 :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (pt_le_block1 _ _) (pt_le_block1 _ _)) (pt_le_block1 _ _)) (pt_le_block1 _ _)
      _ = Assn.block hp13 4 := by
          simp only [block_merge_len]
  have hhdrBQ : (hp13 + sTd ↦ mSurv) * (hp13 + sTd + 1 ↦ eA) * (hp13 + sTd + 2 ↦ vlA) *
      (hp13 + sTd + 3 ↦ elA) * (hp13 + sTd + 4 ↦ origA) ≤ Assn.block (hp13 + sTd) 5 := by
    calc
      (hp13 + sTd ↦ mSurv) * (hp13 + sTd + 1 ↦ eA) * (hp13 + sTd + 2 ↦ vlA) *
          (hp13 + sTd + 3 ↦ elA) * (hp13 + sTd + 4 ↦ origA)
        ≤ Assn.block (hp13 + sTd) 1 * Assn.block (hp13 + sTd + 1) 1 * Assn.block (hp13 + sTd + 2) 1 *
          Assn.block (hp13 + sTd + 3) 1 * Assn.block (hp13 + sTd + 4) 1 :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (pt_le_block1 _ _) (pt_le_block1 _ _)) (pt_le_block1 _ _))
              (pt_le_block1 _ _)) (pt_le_block1 _ _)
      _ = Assn.block (hp13 + sTd) 5 := by
          simp only [block_merge_len]
  have hhp12_le_hp13 : hp12_0 ≤ hp13 := by wr_linarith only [hwt_p_ge, hwt_p_le]
  have hg_pre :
      Assn.block (h + 9) (2 + 2 * F₀.m) *
      Assn.block (h + 9 + (2 + 2 * F₀.m)) sIncR *
      Assn.block (h + 9 + (2 + 2 * F₀.m) + sIncR) sShadR *
      Assn.block hp12_0 (hp13 - hp12_0) *
      Assn.block hp13 4 =
      Assn.block (h + 9) (boA - (h + 9)) := by
    rw [block_merge_eq (by wr_linarith only),
        block_merge_eq (by wr_linarith only),
        block_merge_le (by dsimp only [hp12_0]; wr_linarith only) hhp12_le_hp13,
        block_merge_eq (by have := Nat.add_sub_of_le (show h + 9 ≤ hp13 by dsimp only [hp12_0] at hhp12_le_hp13; wr_linarith only [hhp12_le_hp13]); wr_linarith only [this])]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by
      have := Nat.add_sub_of_le (show h + 9 ≤ hp13 by dsimp only [hp12_0] at hhp12_le_hp13; wr_linarith only [hhp12_le_hp13])
      dsimp only [boA]; wr_linarith only [this])).symm
  have hg_te :
      Assn.block (teA + 2 * D'.treeEdges.length) (D.encode.length - 2 * D'.treeEdges.length) *
      Assn.block (hp13 + sTd) 5 =
      Assn.block (teA + 2 * D'.treeEdges.length) (eA - (teA + 2 * D'.treeEdges.length)) := by
    have hte_sum : 2 * D'.treeEdges.length + (D.encode.length - 2 * D'.treeEdges.length) = D.encode.length :=
      Nat.add_sub_of_le hD'_te_le
    rw [block_merge_eq (by dsimp only [sTd, extendTDSpace, teA, beA, boA]; wr_linarith only [hte_sum])]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [eA, sTd, extendTDSpace, teA, beA, boA]; wr_linarith only [hte_sum])).symm
  have hg_orig :
      Assn.block (origA + mSurv) (F₀.m - mSurv) *
      Assn.block (origA + F₀.m) J.n =
      Assn.block (origA + mSurv) (hp13 + sTd + sBQ - (origA + mSurv)) := by
    have hms_sum : mSurv + (F₀.m - mSurv) = F₀.m := Nat.add_sub_of_le hsurv_le
    rw [block_merge_eq (by wr_linarith only [hms_sum])]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [origA, elA, vlA, eA, mMax]; rw [hsBQ_eq]; wr_linarith only [hms_sum])).symm
  have hbqIn_le : bagQueryInputSize L D' ≤ 5 * (Society.mk J Ω).size + 2 * wtB + 5 := by
    unfold bagQueryInputSize
    wr_linarith only [hLn_raw, hLm_eq, hsurv_le, hF0m_le, hN_def, hds_raw, hD_enc_le]
  have hgapP : h + 9 ≤ boA ∧ boA + (D'.k + 1) ≤ beA ∧ beA + bagTotalSize D' ≤ teA ∧
      teA + 2 * D'.treeEdges.length ≤ eA ∧ eA + 2 * L.graph.m ≤ vlA ∧
      vlA + L.graph.n ≤ elA ∧ elA + L.graph.m ≤ origA ∧ origA + mSurv ≤ hp13 + sTd + sBQ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [boA]; dsimp only [hp12_0] at hhp12_le_hp13; wr_linarith only [hhp12_le_hp13]
    · dsimp only [beA]; wr_linarith only [hD'_k_le]
    · dsimp only [teA]; wr_linarith only [hD'_bag_le]
    · dsimp only [eA, sTd, extendTDSpace, teA, beA, boA]; wr_linarith only [hD'_te_le]
    · dsimp only [vlA, mMax]; wr_linarith only [hLm_eq, hsurv_le]
    · dsimp only [elA]; rw [hLn_raw]; wr_linarith only
    · dsimp only [origA, mMax]; wr_linarith only [hLm_eq, hsurv_le]
    · dsimp only [origA, elA, vlA, eA, mMax]; rw [hsBQ_eq]; wr_linarith only [hsurv_le]
  have hvl_gap : Assn.block (vlA + L.graph.n) (elA - (vlA + L.graph.n)) = 1 := by
    have : elA - (vlA + L.graph.n) = 0 :=
      Nat.sub_eq_zero_of_le (by dsimp only [elA, vlA]; rw [hLn_raw]; wr_linarith only)
    rw [this, Assn.block_zero]
  have hfold_gap :
      (h ↦ D'.k) * (h + 1 ↦ boA) * (h + 2 ↦ beA) * (h + 3 ↦ teA) *
      (h + 4 ↦ mSurv) * (h + 5 ↦ eA) * (h + 6 ↦ vlA) * (h + 7 ↦ elA) * (h + 8 ↦ origA) *
      Assn.block (h + 9) (boA - (h + 9)) *
      Assn.block (boA + (D'.k + 1)) (D.encode.length - (D'.k + 1)) *
      Assn.block (beA + bagTotalSize D') (D.encode.length - bagTotalSize D') *
      Assn.block (teA + 2 * D'.treeEdges.length) (eA - (teA + 2 * D'.treeEdges.length)) *
      Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) *
      Assn.block (elA + L.graph.m) (mMax - L.graph.m) *
      Assn.block (origA + mSurv) (hp13 + sTd + sBQ - (origA + mSurv)) =
      rimPostWidthGapAssn h D'.k boA beA teA mSurv eA vlA elA origA (hp13 + sTd + sBQ) L D' := by
    unfold rimPostWidthGapAssn
    rw [Assn.pure_of_holds hgapP, mul_one, hvl_gap, mul_one,
        show D.encode.length - (D'.k + 1) = beA - (boA + (D'.k + 1)) by
          dsimp only [beA]; exact (Nat.add_sub_add_left boA D.encode.length (D'.k + 1)).symm,
        show D.encode.length - bagTotalSize D' = teA - (beA + bagTotalSize D') by
          dsimp only [teA]; exact (Nat.add_sub_add_left beA D.encode.length (bagTotalSize D')).symm,
        show 2 * mMax - 2 * L.graph.m = vlA - (eA + 2 * L.graph.m) by
          have : vlA = eA + 2 * mMax := by dsimp only [vlA]; wr_linarith only
          rw [this]; exact (Nat.add_sub_add_left eA (2 * mMax) (2 * L.graph.m)).symm,
        show mMax - L.graph.m = origA - (elA + L.graph.m) by
          dsimp only [origA]; exact (Nat.add_sub_add_left elA mMax L.graph.m).symm]
  have hfold_bq :
      Assn.list eA (edgeCells L.graph.edges) * Assn.list vlA L.vLabel * Assn.list elA L.eLabel *
      Assn.list boA (bagOffsets D') * Assn.list beA D'.bags.flatten *
      Assn.list teA (edgeCells D'.treeEdges) =
      bagQueryInputAssn eA vlA elA boA beA teA L D' := rfl
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of f0Ptr (Assn.le_iSup_of oS
    (Assn.le_iSup_of nbS (Assn.le_iSup_of alivePtr (Assn.le_iSup_of h
      (Assn.le_iSup_of boA (Assn.le_iSup_of beA (Assn.le_iSup_of teA
        (Assn.le_iSup_of eA (Assn.le_iSup_of vlA (Assn.le_iSup_of elA
          (Assn.le_iSup_of origA (Assn.le_iSup_of D' le_rfl)))))))))))))) le_rfl)
  have hpost_p :
      [a, f0Ptr, oS, nbS, alivePtr, kDyn, h] = [a, f0Ptr, oS, nbS, alivePtr, kDyn, h] ∧
      h + 9 ≤ hp13 + sTd + sBQ ∧ hp13 + sTd + sBQ ≤ h + rimPostWidthSpace J.n F₀.m wtB ∧
      D'.IsTreeDecomposition L.graph ∧
      Mso.WidthAtMost D' (widthTestBound kDyn) ∧
      bagQueryInputSize L D' ≤ 5 * (Society.mk J Ω).size + 2 * wtB + 5 ∧
      mSurv ≤ F₀.m ∧ L.graph.m = mSurv + J.n ∧
      boA + (D'.k + 1) ≤ hp13 + sTd + sBQ ∧
      beA + bagTotalSize D' ≤ hp13 + sTd + sBQ ∧
      teA + 2 * D'.treeEdges.length ≤ hp13 + sTd + sBQ ∧
      eA + 2 * L.graph.m ≤ hp13 + sTd + sBQ ∧
      vlA + L.graph.n ≤ hp13 + sTd + sBQ ∧
      elA + L.graph.m ≤ hp13 + sTd + sBQ ∧
      origA + mSurv ≤ hp13 + sTd + sBQ := by
    refine ⟨rfl, ?_, hpw_tot, hD'_td, hD'_w, hbqIn_le, hsurv_le, hLm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [hp12_0] at hhp12_le_hp13; wr_linarith only [hhp12_le_hp13]
    · dsimp only [sTd, extendTDSpace, boA]; wr_linarith only [hD'_k_le]
    · dsimp only [sTd, extendTDSpace, beA, boA]; wr_linarith only [hD'_bag_le]
    · dsimp only [sTd, extendTDSpace, teA, beA, boA]; wr_linarith only [hD'_te_le]
    · dsimp only [eA, mMax]; rw [hsBQ_eq]; wr_linarith only [hLm_eq, hsurv_le]
    · dsimp only [vlA, eA, mMax]; rw [hsBQ_eq, hLn_raw]; wr_linarith only
    · dsimp only [elA, vlA, eA, mMax]; rw [hsBQ_eq]; wr_linarith only [hLm_eq, hsurv_le]
    · dsimp only [origA, elA, vlA, eA, mMax]; rw [hsBQ_eq]; wr_linarith only [hsurv_le]
  rw [Assn.pure_of_holds hpost_p, one_mul]
  refine finish_with_gc (a := hp13 + sTd + sBQ + r) (n := rem15) ?_ ?_
  · simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [← hfold_gap, ← hfold_bq, ← hg_pre, ← hg_te, ← hg_orig]
    calc
      _ = ((hp13 ↦ D'.k) * (hp13 + 1 ↦ boA) * (hp13 + 2 ↦ beA) * (hp13 + 3 ↦ teA)) *
          ((hp13 + sTd ↦ mSurv) * (hp13 + sTd + 1 ↦ eA) * (hp13 + sTd + 2 ↦ vlA) *
            (hp13 + sTd + 3 ↦ elA) * (hp13 + sTd + 4 ↦ origA)) *
          (Assn.list a (Society.mk J Ω).encode * Assn.list f0Ptr F₀.encode *
            Assn.adj oS nbS F₀.n (incNbrList F₀_simp) * Assn.list alivePtr alive *
            (h ↦ D'.k) * (h + 1 ↦ boA) * (h + 2 ↦ beA) * (h + 3 ↦ teA) *
            (h + 4 ↦ mSurv) * (h + 5 ↦ eA) * (h + 6 ↦ vlA) * (h + 7 ↦ elA) * (h + 8 ↦ origA) *
            Assn.block (h + 9) (2 + 2 * F₀.m) *
            Assn.block (h + 9 + (2 + 2 * F₀.m)) sIncR *
            Assn.block (h + 9 + (2 + 2 * F₀.m) + sIncR) sShadR *
            Assn.block hp12_0 (hp13 - hp12_0) *
            Assn.block (boA + (D'.k + 1)) (D.encode.length - (D'.k + 1)) *
            Assn.block (beA + bagTotalSize D') (D.encode.length - bagTotalSize D') *
            Assn.block (teA + 2 * D'.treeEdges.length) (D.encode.length - 2 * D'.treeEdges.length) *
            Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) *
            Assn.block (elA + L.graph.m) (mMax - L.graph.m) *
            Assn.block (origA + mSurv) (F₀.m - mSurv) *
            Assn.block (origA + F₀.m) J.n *
            Assn.list eA (edgeCells L.graph.edges) * Assn.list vlA L.vLabel * Assn.list elA L.eLabel *
            Assn.list boA (bagOffsets D') * Assn.list beA D'.bags.flatten *
            Assn.list teA (edgeCells D'.treeEdges) *
            Assn.list origA survVals *
            Assn.free (hp13 + sTd + sBQ) r * Assn.free (hp13 + sTd + sBQ + r) rem15) := by
          rw [show oR = h + 9 + (2 + 2 * F₀.m) from hoR, hkBags, hD'_eq, hD'_def, hbeAddr, hteAddr,
              heAddr, hvlAddr, helAddr, horigAddr]
          dsimp only [sIncR, sShadR]
          ac_rfl
      _ ≤ Assn.block hp13 4 * Assn.block (hp13 + sTd) 5 * _ :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hhdrTd hhdrBQ) le_rfl
      _ = _ := by ac_rfl
  · have hsIncR_z : (sIncR : ℤ) = (F_res.n : ℤ) + 1 + 4 * (F_res.m : ℤ) := by exact_mod_cast hsIncR_def
    have hsShadR_z : (sShadR : ℤ) = 2 + 3 * (F_res.m : ℤ) + (F_res.n : ℤ) := by exact_mod_cast hsShadR_def
    have hwt_z : (C_wt kDyn : ℤ) * ((G_simp.size : ℤ) + 1) ≤ (wtB : ℤ) := by
      have : (C_wt kDyn * (G_simp.size + 1) : ℤ) ≤ (wtB : ℤ) := by exact_mod_cast hwt_budget_le
      exact this
    have hDenc_z : (D.encode.length : ℤ) ≤ (wtB : ℤ) := by exact_mod_cast hD_enc_le
    have hFres_n_z : (F_res.n : ℤ) = (F₀.n : ℤ) := by exact_mod_cast hFres_n
    have hFres_m_z : (F_res.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hFres_m_le
    have hF0n_z : (F₀.n : ℤ) = (J.n : ℤ) + 1 := by exact_mod_cast hF0_n
    have hShm_z : (F₀_simp.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hSh_m
    have hcost_z : (rimPostWidthCost J.n F₀.m Ω.length wtB : ℤ) =
        330 * (J.n : ℤ) + 870 * (F₀.m : ℤ) + 200 * (Ω.length : ℤ) + 121 * (wtB : ℤ) + 1300 := by
      exact_mod_cast hcost_def
    have hbq_z : (buildRimQueryCost J Ω F₀_simp : ℤ) =
        200 * ((J.n : ℤ) + (F₀.m : ℤ) + (F₀_simp.m : ℤ) + (Ω.length : ℤ) + 1) + 300 := by
      unfold buildRimQueryCost; rw [hF0_def]; push_cast; ring
    unfold incBuildCost simpleShadowCost
    push_cast
    wr_linarith only [hsIncR_z, hsShadR_z, hwt_z, hDenc_z, hFres_n_z, hFres_m_z, hF0n_z, hShm_z, hcost_z, hbq_z]


end MinorDecomp
