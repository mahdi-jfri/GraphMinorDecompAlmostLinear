module

public import MinorDecomp.Rim.RimFits
public import MinorDecomp.Drivers.DecomposeContracts
import MinorDecomp.Wram.PackAtom
import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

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

private lemma simpleShadow_parts_le_block {a : ℕ} {G G_simp : Graph} {origE : List ℕ}
    (hSh : IsSimpleShadow G G_simp origE) (hm : G_simp.m ≤ G.m) :
    Assn.list a G_simp.encode *
    Assn.block (a + 1 + 1 + (G_simp.m + G_simp.m)) (G.m + G.m - (G_simp.m + G_simp.m)) *
    Assn.list (a + 1 + 1 + (G.m + G.m)) origE *
    Assn.block (a + 1 + 1 + (G.m + G.m) + G_simp.m) (G.m - G_simp.m) *
    Assn.block (a + 1 + 1 + (G.m + G.m) + G.m) G.n ≤
    Assn.block a (1 + 1 + (G.m + G.m) + G.m + G.n) := by
  have h1 : Assn.list a G_simp.encode ≤ Assn.block a (1 + 1 + (G_simp.m + G_simp.m)) :=
    Assn.list_le_block (by rw [graph_encode_length]; omega)
  have h2 : Assn.list (a + 1 + 1 + (G.m + G.m)) origE ≤
      Assn.block (a + 1 + 1 + (G.m + G.m)) G_simp.m :=
    Assn.list_le_block hSh.2.2.2.1
  calc _ ≤ Assn.block a (1 + 1 + (G_simp.m + G_simp.m)) *
            Assn.block (a + 1 + 1 + (G_simp.m + G_simp.m)) (G.m + G.m - (G_simp.m + G_simp.m)) *
            Assn.block (a + 1 + 1 + (G.m + G.m)) G_simp.m *
            Assn.block (a + 1 + 1 + (G.m + G.m) + G_simp.m) (G.m - G_simp.m) *
            Assn.block (a + 1 + 1 + (G.m + G.m) + G.m) G.n :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le h1 le_rfl) h2) le_rfl) le_rfl
    _ = Assn.block a (1 + 1 + (G.m + G.m) + G.m + G.n) := by
        rw [show a + 1 + 1 + (G_simp.m + G_simp.m) = a + (1 + 1 + (G_simp.m + G_simp.m)) by omega,
            ← Assn.block_add,
            show 1 + 1 + (G_simp.m + G_simp.m) + (G.m + G.m - (G_simp.m + G_simp.m)) =
              1 + 1 + (G.m + G.m) by omega,
            show a + 1 + 1 + (G.m + G.m) = a + (1 + 1 + (G.m + G.m)) by omega,
            ← Assn.block_add,
            show a + (1 + 1 + (G.m + G.m)) + G_simp.m = a + (1 + 1 + (G.m + G.m) + G_simp.m) by omega,
            ← Assn.block_add,
            show 1 + 1 + (G.m + G.m) + G_simp.m + (G.m - G_simp.m) =
              1 + 1 + (G.m + G.m) + G.m by omega,
            show a + (1 + 1 + (G.m + G.m)) + G.m = a + (1 + 1 + (G.m + G.m) + G.m) by omega,
            ← Assn.block_add]

private lemma se_swap_head {w : ℕ} {P : Program} {ns : List String} {l : List ℕ} {c : ℤ}
    {A B : Assn} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w P ns l c (B :: A :: Hs) s Q) : SE w P ns l c (A :: B :: Hs) s Q := by
  unfold SE at h ⊢
  have heq : (A :: B :: Hs).prod = (B :: A :: Hs).prod := by simp only [List.prod_cons]; ac_rfl
  rwa [heq]

private lemma se_pull_list4 {w : ℕ} {P : Program} {ns : List String} {l : List ℕ} {c : ℤ}
    {a v0 v1 v2 v3 : ℕ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hperm : Hs.prod = Assn.list a [v0, v1, v2, v3] * Hs'.prod)
    (h : SE w P ns l c (Assn.list a [v0, v1, v2, v3] :: Hs') s Q) :
    SE w P ns l c Hs s Q := by
  unfold SE at h ⊢
  rw [hperm, ← List.prod_cons]; exact h

private lemma se_pull_list5 {w : ℕ} {P : Program} {ns : List String} {l : List ℕ} {c : ℤ}
    {a v0 v1 v2 v3 v4 : ℕ} {Hs Hs' : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (hperm : Hs.prod = Assn.list a [v0, v1, v2, v3, v4] * Hs'.prod)
    (h : SE w P ns l c (Assn.list a [v0, v1, v2, v3, v4] :: Hs') s Q) :
    SE w P ns l c Hs s Q := by
  unfold SE at h ⊢
  rw [hperm, ← List.prod_cons]; exact h

private lemma rimPrep_gap2_merge (ebS0 n m : ℕ) :
    Assn.block ebS0 (m + m) *
    Assn.block (ebS0 + (m + m)) n *
    Assn.block (ebS0 + (m + m) + n) n *
    Assn.block (ebS0 + (m + m) + n + n) (n + 1) =
    Assn.block ebS0 (m + m + n + n + (n + 1)) := by
  rw [← Assn.block_add,
      show ebS0 + (m + m) + n = ebS0 + (m + m + n) by omega, ← Assn.block_add,
      show ebS0 + (m + m + n) + n = ebS0 + (m + m + n + n) by omega, ← Assn.block_add]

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

private lemma fres_blk_le {a k : ℕ} {l : List ℕ} (h : l.length ≤ k) :
    Assn.list a l * Assn.block (a + l.length) (k - l.length) ≤ Assn.block a k := by
  calc _ ≤ Assn.block a l.length * Assn.block (a + l.length) (k - l.length) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
    _ = Assn.block a k := by rw [block_merge_len, Nat.add_sub_of_le h]

private lemma wtOut_le_block {a p e : ℕ} {l : List ℕ}
    (h1 : a + 2 ≤ p) (h2 : p + l.length ≤ e) :
    (a ↦ p) * (a + 1 ↦ l.length) * Assn.block (a + 2) (p - (a + 2)) *
    Assn.list p l * Assn.block (p + l.length) (e - (p + l.length)) ≤
    Assn.block a (e - a) := by
  calc _ ≤ Assn.block a 1 * Assn.block (a + 1) 1 * Assn.block (a + 2) (p - (a + 2)) *
           Assn.block p l.length * Assn.block (p + l.length) (e - (p + l.length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (pt_le_block1 _ _) (pt_le_block1 _ _)) le_rfl)
          (Assn.list_le_block rfl)) le_rfl
    _ = Assn.block a (e - a) := by
        rw [block_merge_len a 1 1,
            block_merge_le (a := a) (b := a + 2) (c := p) (n := 1 + 1) (by omega) h1,
            block_merge_eq (a := a) (b := p) (n := p - a) (m := l.length) (by omega),
            block_merge_le (a := a) (b := p + l.length) (c := e) (n := p - a + l.length) (by omega) h2]

private lemma rimPostWidth_ac_merge
    {H9 A_in G_pre BQ_td G_bo G_be G_te_raw G_p14 BQ_q G_e G_el G_orig L_orig F_r F_rem : Assn} :
    H9 * ((G_pre * BQ_td * G_bo * G_be * G_te_raw) * A_in * BQ_q * G_e * G_el * G_p14 * G_orig * L_orig * (F_r * F_rem)) =
    A_in * (H9 * G_pre * G_bo * G_be * (G_te_raw * G_p14) * G_e * G_el * G_orig) * (BQ_q * BQ_td) * L_orig * F_r * F_rem := by
  ac_rfl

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

private lemma rimPrep_tail {w d b : ℕ} {P : Program}
    {bfsP revOrdP lastPosP : ℕ}
    (hBfs : Meets w P bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hRev : Meets w P revOrdP (revDistOrderSpec w))
    (hLP : Meets w P lastPosP (computeLastPosSpec w))
    {J : Graph} {Ω : List ℕ} {F₀ G_simp : Graph}
    {a h p1 p2 p3 p4 sInc0 sShad0 sIncS rem4 r : ℕ} {c : ℤ} {F_hdr F_p3 : Assn}
    (hH : RimHypotheses J Ω d b)
    (hhF : h + rimPrepSpace J.n J.m Ω.length + r < 2 ^ w)
    (hF0_def : rimAugGraph J Ω = F₀)
    (hF0_n : F₀.n = J.n + 1)
    (hsp_def : rimPrepSpace J.n J.m Ω.length = 9 * (J.n + 1) + 13 * F₀.m + 14)
    (hp1_def : h + 7 + F₀.encode.length = p1)
    (hp2_def : p1 + sInc0 = p2) (hp3_def : p2 + sShad0 = p3)
    (hsIncS_def : G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) = sIncS)
    (hp4_def : p3 + sIncS = p4) (hp4_end : p4 + rem4 = h + rimPrepSpace J.n J.m Ω.length)
    (hrem4_lb : 6 * G_simp.n + 1 ≤ rem4)
    (hSh_s : G_simp.IsSimple) (hSh_n : G_simp.n = F₀.n)
    (hSh_adj : G_simp.adj = F₀.adj) (hmSh0 : G_simp.m ≤ F₀.m)
    (hF_hdr : Assn.free h 7 * Assn.list a (Society.mk J Ω).encode = packAssn F_hdr)
    (hF_p3 : packAssn F_hdr * Assn.list (h + 7) F₀.encode * Assn.block p1 sInc0 *
      Assn.block p2 sShad0 *
      Assn.block (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m) = packAssn F_p3)
    (hc : 0 ≤ c - ↑(G_simp.n + G_simp.n) - ↑(bfsCost G_simp.n (start (incNbrList G_simp) G_simp.n)) -
      7 - ↑(160 * G_simp.n + 200) - 17 -
      ↑(50 * G_simp.n + 45 * start (incNbrList G_simp) G_simp.n + 100) - 7 - ↑(6 * 7 + 2)) :
    SE w P ["a", "h", "nJ", "n0", "f0Ptr", "hp1", "m0", "hp2", "oF0", "nbF0", "ebF0",
            "hp3", "hp4", "oS", "nbS", "hp5", "hp6", "ordPtr", "posPtr", "hp7"]
      [a, h, J.n, F₀.n, h + 7, p1, F₀.m, p2, p1, p1 + F₀.n + 1, p1 + F₀.n + 1 + (F₀.m + F₀.m),
       p3, p4, p3, p3 + G_simp.n + 1, 0, 0, 0, 0, 0]
      c [packAssn F_p3, Assn.free p4 (rem4 + r), Assn.adj p3 (p3 + G_simp.n + 1) G_simp.n (incNbrList G_simp)]
      (Stmt.call 15 bfsP [Expr.reg 13, Expr.reg 14, Expr.reg 3, Expr.reg 2, Expr.reg 12] ;;
       Stmt.call 16 revOrdP [Expr.reg 12, Expr.reg 3, Expr.reg 15] ;;
       Stmt.assign 17 (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 15) (Expr.reg 3)) (Expr.const 1)) ;;
       Stmt.assign 18 (Expr.bin BinOp.add (Expr.reg 17) (Expr.reg 3)) ;;
       Stmt.call 19 lastPosP [Expr.reg 13, Expr.reg 14, Expr.reg 18, Expr.reg 3, Expr.reg 16] ;;
       storeHdrStmt 1 0 [4, 13, 14, 17, 16, 3, 6] (.ret (.reg 19)))
      (fun o _ => (rimPrepSpec w d b).post ({ graph := J, sites := Ω }, r) [a, h] o.value) := by
  have hS : (Society.mk J Ω).IsValid := hH.1
  have hOm4 : 4 ≤ Ω.length := hH.2.1
  -- 5. `hp5 := bfsP(oS, nbS, n0, nJ, hp4)`
  obtain ⟨rem5, hrem5⟩ := MinorDecomp.Wram.exists_split_add (A := rem4) (B := G_simp.n + G_simp.n)
    (by wr_linarith only [hrem4_lb])
  sep_apply free_split_eq (a := p4) (b := G_simp.n + G_simp.n) (c := rem5 + r) (by wr_linarith only [hrem5])
  apply se_pull_free_to_tank (a := p4) (n := G_simp.n + G_simp.n)
  have hGlt : ∀ u < G_simp.n, ∀ v ∈ incNbrList G_simp u, v < G_simp.n := fun _ _ _ hv =>
    incNbrList_lt hSh_s.1 hv
  have hstartS : start (incNbrList G_simp) G_simp.n = G_simp.m + G_simp.m :=
    start_incNbrList_eq hSh_s.1
  have hJn_ltS : J.n < G_simp.n := by wr_linarith only [hSh_n, hF0_n]
  have hbfs_fit : p4 + G_simp.n + G_simp.n < 2 ^ w := by wr_linarith only [hhF, hp4_end, hrem5]
  sep_step from (G_simp.n, incNbrList G_simp, J.n, 0)
  clear hBfs hJn_ltS hbfs_fit
  sep_apply MinorDecomp.tank_zero_eq_one
  let p5 := p4 + G_simp.n + G_simp.n
  have hp5_end : p5 + rem5 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p5]; wr_linarith only [hp4_end, hrem5]
  rw [show hp5 = p5 from hhp5, show p4 + (G_simp.n + G_simp.n) = p5 by dsimp only [p5]; wr_linarith only]
  sep_apply dists_unfold p4 G_simp.n (incNbrList G_simp) J.n
  have hD_bfs : BfsDist G_simp.n (incNbrList G_simp) J.n D_bfs := by assumption
  have hConn : G_simp.IsConnectedSet {v | v < G_simp.n} :=
    rimAugGraph_connected_of_hyp hH (by rw [hF0_def]; exact hSh_n) (by rw [hF0_def]; exact hSh_adj)
  have hhub_ltS : outerHub J < G_simp.n := by unfold outerHub; wr_linarith only [hSh_n, hF0_n]
  have hD_props := bfsDist_of_connected hSh_s hConn hhub_ltS hD_bfs
  -- 6. `hp6 := revOrdP(hp4, n0, hp5)`
  obtain ⟨rem6, hrem6⟩ := MinorDecomp.Wram.exists_split_add (A := rem5) (B := G_simp.n + 1 + G_simp.n + G_simp.n)
    (by wr_linarith only [hrem4_lb, hrem5])
  rw [show rem5 + r = G_simp.n + 1 + G_simp.n + G_simp.n + (rem6 + r) by wr_linarith only [hrem6]]
  have hD_len : D_bfs.length = G_simp.n := hD_bfs.1
  have hG_n_pos : 0 < G_simp.n := by wr_linarith only [hSh_n, hF0_n]
  have hD_lt : ∀ v < G_simp.n, D_bfs.getD v 0 < G_simp.n := hD_props.1
  have hrev_fit : p5 + G_simp.n + 1 + G_simp.n + G_simp.n < 2 ^ w := by wr_linarith only [hhF, hp5_end, hrem6]
  sep_step from (D_bfs, G_simp.n, rem6 + r)
  clear hRev hD_len hG_n_pos hD_lt hrev_fit
  let p6 := p5 + G_simp.n + 1 + G_simp.n + G_simp.n
  have hp6_end : p6 + rem6 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p6]; wr_linarith only [hp5_end, hrem6]
  rw [show hp6 = p6 from hhp6]
  sep_apply Assn.list_le_block hD_bfs.1
  -- `ordPtr := hp5 + n0 + 1; posPtr := ordPtr + n0`
  have hord_w1 : p5 + F₀.n < 2 ^ w := by dsimp only [p6] at hp6_end; wr_linarith only [hhF, hp6_end, hSh_n]
  have hord_w2 : p5 + F₀.n + 1 < 2 ^ w := by dsimp only [p6] at hp6_end; wr_linarith only [hhF, hp6_end, hSh_n]
  have hpos_w : p5 + F₀.n + 1 + F₀.n < 2 ^ w := by dsimp only [p6] at hp6_end; wr_linarith only [hhF, hp6_end, hSh_n]
  sep_step; sep_step
  clear hord_w1 hord_w2 hpos_w
  let ordP := p5 + G_simp.n + 1
  have hordP_eq : ordPtr = ordP := by dsimp only [ordP]; wr_linarith only [hordPtr, hSh_n]
  have hposP_eq : posPtr = ordP + G_simp.n := by wr_linarith only [hposPtr, hordP_eq, hSh_n]
  rw [hordP_eq, hposP_eq]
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
  clear hord_def hpos_def hD_bfs hD_props hConn hhub_ltS
  obtain ⟨rem7, hrem7⟩ := MinorDecomp.Wram.exists_split_add (A := rem6) (B := G_simp.n)
    (by wr_linarith only [hrem4_lb, hrem5, hrem6])
  rw [show rem6 + r = G_simp.n + (rem7 + r) by wr_linarith only [hrem7]]
  have hlp_fit : p6 + G_simp.n < 2 ^ w := by wr_linarith only [hhF, hp6_end, hrem7]
  have hlp_stfit : start (incNbrList G_simp) G_simp.n < 2 ^ w := by
    rw [hstartS]; wr_linarith only [hhF, hp4_end, hp4_def, hsIncS_def]
  sep_step from (incNbrList G_simp, pos, G_simp.n, rem7 + r)
  clear hLP hGlt hlp_fit hlp_stfit
  let p7 := p6 + G_simp.n
  have hhp7_eq : hp7 = p7 := by dsimp only [p7]; wr_linarith only [hhp7]
  have hp7_end : p7 + rem7 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p7]; wr_linarith only [hp6_end, hrem7]
  rw [hhp7_eq]
  sep_apply Assn.list_le_block hpos_len
  obtain ⟨lastPos, hlp_def⟩ : ∃ lp, lastPosList (incNbrList G_simp) pos G_simp.n = lp := ⟨_, rfl⟩
  rw [hlp_def] at hRDO_raw ⊢
  clear hlp_def
  -- Unpack `F_p3` and `F_hdr` and put `Assn.free h 7` at head, then ONE `se_store_hdr_ret` call!!
  sep_apply hF_p3.symm
  sep_apply hF_hdr.symm
  obtain ⟨F_all, hF_all⟩ := pack_exists
    (Assn.list a (Society.mk J Ω).encode * Assn.list (h + 7) F₀.encode *
     Assn.block p1 sInc0 * Assn.block p2 sShad0 *
     Assn.block (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m) *
     Assn.block (p4 + G_simp.n) G_simp.n * Assn.block p4 G_simp.n *
     Assn.block p5 (G_simp.n + 1) * Assn.list ordP ord *
     Assn.adj p3 (p3 + G_simp.n + 1) G_simp.n (incNbrList G_simp) *
     Assn.block (ordP + G_simp.n) G_simp.n * Assn.list p6 lastPos *
     Assn.free p7 (rem7 + r))
  sep_apply hF_all
  refine se_store_hdr_ret (rBase := 1) (h := h) (rRet := 19) (rs := [4, 13, 14, 17, 16, 3, 6])
    rfl (show h + 7 < 2 ^ w by wr_linarith only [hhF, hsp_def]) ?_
  dsimp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.prod_cons, List.prod_nil, rimPrepSpec, Outcome.value]
  rw [mul_one, hF0_def]
  have hgap1 : Assn.block p1 sInc0 * Assn.block p2 sShad0 = Assn.block p1 (p3 - p1) := by
    rw [← hp2_def, block_merge_len]; congr 1
    exact (Nat.sub_eq_of_eq_add (by wr_linarith only [hp2_def, hp3_def])).symm
  have hgap2 :
      Assn.block (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m) *
      Assn.block p4 G_simp.n * Assn.block (p4 + G_simp.n) G_simp.n * Assn.block p5 (G_simp.n + 1) =
      Assn.block (p3 + G_simp.n + 1 + 2 * G_simp.m) (ordP - (p3 + G_simp.n + 1 + 2 * G_simp.m)) := by
    have h4 : p4 = p3 + G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) := by
      wr_linarith only [hp4_def, hsIncS_def]
    have h5 : p5 = p3 + G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) + G_simp.n + G_simp.n := by
      dsimp only [p5]; wr_linarith only [h4]
    rw [h4, h5, rimPrep_gap2_merge,
        show p3 + G_simp.n + 1 + (G_simp.m + G_simp.m) = p3 + G_simp.n + 1 + 2 * G_simp.m by wr_linarith only]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [ordP]; wr_linarith only [h5])).symm
  have hgap3 : Assn.block (ordP + G_simp.n) G_simp.n =
      Assn.block (ordP + F₀.n) (p6 - (ordP + F₀.n)) := by
    rw [hSh_n]; congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [p6, ordP]; wr_linarith only [hSh_n])).symm
  have hgapP : h + 7 = h + 7 ∧ h + 7 + F₀.encode.length ≤ p3 ∧ p3 + G_simp.n + 1 = p3 + F₀.n + 1 ∧
      p3 + G_simp.n + 1 + 2 * G_simp.m ≤ ordP ∧ ordP + F₀.n ≤ p6 ∧ p7 = p6 + F₀.n :=
    ⟨rfl, by wr_linarith only [hp1_def, hp2_def, hp3_def], by wr_linarith only [hSh_n],
     by dsimp only [ordP, p5]; wr_linarith only [hp4_def, hsIncS_def],
     by dsimp only [p6, ordP]; wr_linarith only [hSh_n], by dsimp only [p7]; wr_linarith only [hSh_n]⟩
  have hfold_gap :
      Assn.list h [h + 7, p3, p3 + G_simp.n + 1, ordP, p6, F₀.n, F₀.m] *
      Assn.block p1 (p3 - p1) *
      Assn.block (p3 + G_simp.n + 1 + 2 * G_simp.m) (ordP - (p3 + G_simp.n + 1 + 2 * G_simp.m)) *
      Assn.block (ordP + F₀.n) (p6 - (ordP + F₀.n)) =
      rimPrepGapAssn h (h + 7) p3 (p3 + G_simp.n + 1) ordP p6 p7 F₀ G_simp := by
    unfold rimPrepGapAssn
    rw [list7_eq_pts, Assn.pure_of_holds hgapP, mul_one, hp1_def]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of h (Assn.le_iSup_of (h + 7)
    (Assn.le_iSup_of p3 (Assn.le_iSup_of (p3 + G_simp.n + 1) (Assn.le_iSup_of ordP
      (Assn.le_iSup_of p6 (Assn.le_iSup_of G_simp (Assn.le_iSup_of ord
        (Assn.le_iSup_of pos (Assn.le_iSup_of lastPos le_rfl))))))))))) le_rfl)
  have hfacts :
      [a, h] = [a, h] ∧
      h + 7 ≤ p7 ∧ p7 ≤ h + rimPrepSpace J.n J.m Ω.length ∧
      G_simp.IsSimple ∧ G_simp.n = F₀.n ∧ G_simp.adj = F₀.adj ∧ G_simp.m ≤ F₀.m ∧
      RevDistOrder G_simp (outerHub J) ord pos lastPos ∧
      h + 7 + F₀.encode.length ≤ p7 ∧
      p3 + F₀.n + 1 ≤ p7 ∧
      p3 + G_simp.n + 1 + 2 * G_simp.m ≤ p7 ∧
      ordP + F₀.n ≤ p7 ∧
      p6 + F₀.n ≤ p7 :=
    ⟨rfl, by dsimp only [p7, p6, p5]; wr_linarith only [hp1_def, hp2_def, hp3_def, hp4_def],
     by wr_linarith only [hp7_end], hSh_s, hSh_n, hSh_adj, hmSh0, hRDO_raw,
     by dsimp only [p7, p6, p5]; wr_linarith only [hp1_def, hp2_def, hp3_def, hp4_def],
     by dsimp only [p7, p6, p5]; wr_linarith only [hp4_def, hsIncS_def, hSh_n],
     by dsimp only [p7, p6, p5]; wr_linarith only [hp4_def, hsIncS_def],
     by dsimp only [p7, p6, ordP]; wr_linarith only [hSh_n],
     by dsimp only [p7]; wr_linarith only [hSh_n]⟩
  rw [Assn.pure_of_holds hfacts, one_mul]
  refine finish_with_gc_free (a := p7 + r) (n := rem7) ?_ hc
  refine le_of_eq ?_
  rw [← hF_all, show rem7 + r = r + rem7 from Nat.add_comm rem7 r,
      Assn.free_add' p7 r rem7,
      ← hfold_gap, ← hgap1, ← hgap2, ← hgap3,
      show Assn.adj p3 (p3 + G_simp.n + 1) G_simp.n (incNbrList G_simp) =
        Assn.adj p3 (p3 + G_simp.n + 1) F₀.n (incNbrList G_simp) by rw [hSh_n]]
  ac_rfl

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
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hInc' := hInc hw1
  have hShad' := hShad hw1
  clear hInc hShad
  have ha0 : 0 < (Society.mk J Ω).encode.length := by rw [society_encode_length]; wr_omega
  sep_step
  rw [society_encode_get0 (Society.mk J Ω)] at hnJ; subst hnJ
  sep_step; sep_step
  have hn0_F0 : n0 = F₀.n := by wr_linarith only [hn0, hF0_n]
  obtain ⟨rem1, hrem1⟩ := MinorDecomp.Wram.exists_split_add (A := rimPrepSpace J.n J.m Ω.length)
    (B := 7 + F₀.encode.length) (by wr_linarith only [hF0_n, hF0_enc, hsp_def])
  sep_apply free_split_eq (a := h) (b := 7) (c := F₀.encode.length + (rem1 + r)) (by wr_linarith only [hrem1])
  rw [← hF0_def] at hF0_enc ⊢
  sep_step from (Society.mk J Ω, rem1 + r)
  clear hAug
  rw [hF0_def] at hF0_enc hhp1 ⊢
  let p1 := h + 7 + F₀.encode.length
  have hp1_end : p1 + rem1 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p1]; wr_linarith only [hrem1]
  rw [show hp1 = p1 from hhp1]
  obtain ⟨F_hdr, hF_hdr⟩ := pack_exists (Assn.free h 7 * Assn.list a (Society.mk J Ω).encode)
  sep_apply hF_hdr
  have hf0_1 : 1 < F₀.encode.length := by wr_linarith only [hF0_enc]
  sep_step
  rw [graph_encode_get1 F₀] at hm0; subst hm0
  let sInc0 := F₀.n + 1 + (F₀.m + F₀.m) + (F₀.m + F₀.m)
  obtain ⟨rem2, hrem2⟩ := MinorDecomp.Wram.exists_split_add (A := rem1) (B := sInc0)
    (by dsimp only [sInc0]; wr_linarith only [hrem1, hF0_n, hF0_enc, hsp_def])
  sep_apply free_split_eq (a := p1) (b := sInc0) (c := rem2 + r) (by wr_linarith only [hrem2])
  apply se_pull_free_to_tank (a := p1) (n := sInc0)
  have hinc0_g : h + 7 + 1 + 1 < 2 ^ w := by wr_linarith only [hhF, hsp_def]
  have hinc0_h : p1 + F₀.n + 1 + (F₀.m + F₀.m) + (F₀.m + F₀.m) < 2 ^ w := by
    dsimp only [sInc0] at hrem2; wr_linarith only [hhF, hp1_end, hrem2]
  sep_step from (F₀, 0)
  clear hinc0_g hinc0_h
  sep_apply MinorDecomp.tank_zero_eq_one
  let p2 := p1 + sInc0
  have hp2_end : p2 + rem2 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p2]; wr_linarith only [hp1_end, hrem2]
  rw [show hp2 = p2 by dsimp only [p2, sInc0]; wr_linarith only [hhp2]]
  have hnbF0_w1 : p1 + n0 < 2 ^ w := by dsimp only [p2, sInc0] at hp2_end; wr_linarith only [hhF, hp2_end, hn0_F0]
  have hnbF0_w2 : p1 + n0 + 1 < 2 ^ w := by dsimp only [p2, sInc0] at hp2_end; wr_linarith only [hhF, hp2_end, hn0_F0]
  have hebF0_w1 : p1 + n0 + 1 + F₀.m < 2 ^ w := by dsimp only [p2, sInc0] at hp2_end; wr_linarith only [hhF, hp2_end, hn0_F0]
  have hebF0_w2 : p1 + n0 + 1 + F₀.m + F₀.m < 2 ^ w := by dsimp only [p2, sInc0] at hp2_end; wr_linarith only [hhF, hp2_end, hn0_F0]
  sep_step; sep_step; sep_step
  clear hnbF0_w1 hnbF0_w2 hebF0_w1 hebF0_w2
  have hnbF0_eq : nbF0 = p1 + F₀.n + 1 := by wr_linarith only [hnbF0, hn0_F0]
  have hebF0_eq : ebF0 = p1 + F₀.n + 1 + (F₀.m + F₀.m) := by wr_linarith only [hebF0, hnbF0_eq]
  rw [hnbF0_eq, hebF0_eq]
  let sShad0 := 1 + 1 + (F₀.m + F₀.m) + F₀.m + F₀.n
  obtain ⟨rem3, hrem3⟩ := MinorDecomp.Wram.exists_split_add (A := rem2) (B := sShad0)
    (by dsimp only [sInc0, sShad0] at hrem2 ⊢; wr_linarith only [hrem1, hrem2, hF0_n, hF0_enc, hsp_def])
  sep_apply free_split_eq (a := p2) (b := sShad0) (c := rem3 + r) (by wr_linarith only [hrem3])
  apply se_pull_free_to_tank (a := p2) (n := sShad0)
  have hshad0_fit : p2 + 1 + 1 + (F₀.m + F₀.m) + F₀.m + F₀.n < 2 ^ w := by
    dsimp only [sShad0] at hrem3; wr_linarith only [hhF, hp2_end, hrem3]
  sep_step from (F₀, 0)
  clear hShad' hshad0_fit
  sep_apply MinorDecomp.tank_zero_eq_one
  let p3 := p2 + sShad0
  have hp3_end : p3 + rem3 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p3]; wr_linarith only [hp2_end, hrem3]
  rw [show hp3 = p3 by dsimp only [p3, sShad0]; wr_linarith only [hhp3]]
  sep_apply incAssn_le_block hF0_val
  sep_apply simpleShadowAssn_unfold p2 F₀
  have hSh0 : IsSimpleShadow F₀ G_simp origE := by assumption
  have hmSh0 : G_simp.m ≤ F₀.m := by assumption
  have hSh_n : G_simp.n = F₀.n := hSh0.1
  have hSh_s : G_simp.IsSimple := hSh0.2.1
  have hSh_adj : G_simp.adj = F₀.adj := hSh0.2.2.1
  let sIncS := G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m)
  have hrem3_lb : sIncS + 6 * G_simp.n + 1 ≤ rem3 := by
    dsimp only [sInc0, sShad0, sIncS] at hrem2 hrem3 ⊢
    wr_linarith only [hrem1, hrem2, hrem3, hF0_n, hF0_enc, hsp_def, hSh_n, hmSh0]
  obtain ⟨rem4, hrem4⟩ := MinorDecomp.Wram.exists_split_add (A := rem3) (B := sIncS) (by wr_linarith only [hrem3_lb])
  sep_apply free_split_eq (a := p3) (b := sIncS) (c := rem4 + r) (by wr_linarith only [hrem4])
  apply se_pull_free_to_tank (a := p3) (n := sIncS)
  have hincS_g : p2 + 1 + 1 < 2 ^ w := by dsimp only [p3, sShad0] at hp3_end; wr_linarith only [hhF, hp3_end]
  have hincS_h : p3 + G_simp.n + 1 + (G_simp.m + G_simp.m) + (G_simp.m + G_simp.m) < 2 ^ w := by
    dsimp only [sIncS] at hrem4; wr_linarith only [hhF, hp3_end, hrem4]
  have hG_val : G_simp.IsValid := hSh_s.1
  sep_step from (G_simp, 0)
  clear hInc' hG_val hincS_g hincS_h
  sep_apply MinorDecomp.tank_zero_eq_one
  let p4 := p3 + sIncS
  have hp4_end : p4 + rem4 = h + rimPrepSpace J.n J.m Ω.length := by dsimp only [p4]; wr_linarith only [hp3_end, hrem4]
  rw [show hp4 = p4 by dsimp only [p4, sIncS]; wr_linarith only [hhp4]]
  sep_apply simpleShadow_parts_le_block hSh0 hmSh0
  unfold incAssn
  have hebS_blk : Assn.list (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m))
      (targets G_simp.n (incEidList G_simp)) ≤
      Assn.block (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m) :=
    Assn.list_le_block (length_targets_incEidList hSh_s.1)
  sep_apply hebS_blk
  obtain ⟨F_p3, hF_p3⟩ := pack_exists
    (packAssn F_hdr * Assn.list (h + 7) F₀.encode * Assn.block p1 sInc0 * Assn.block p2 sShad0 *
      Assn.block (p3 + G_simp.n + 1 + (G_simp.m + G_simp.m)) (G_simp.m + G_simp.m))
  sep_apply hF_p3
  have hnbS_w1 : p3 + n0 < 2 ^ w := by dsimp only [p4, sIncS] at hp4_end; wr_linarith only [hhF, hp4_end, hn0_F0, hSh_n]
  have hnbS_w2 : p3 + n0 + 1 < 2 ^ w := by dsimp only [p4, sIncS] at hp4_end; wr_linarith only [hhF, hp4_end, hn0_F0, hSh_n]
  sep_step; sep_step
  clear hnbS_w1 hnbS_w2
  rw [show nbS = p3 + G_simp.n + 1 by wr_linarith only [hnbS, hn0_F0, hSh_n], hn0_F0]
  refine rimPrep_tail hBfs hRev hLP hH hhF hF0_def hF0_n hsp_def rfl rfl rfl rfl rfl hp4_end
    (by wr_linarith only [hrem3_lb, hrem4]) hSh_s hSh_n hSh_adj hmSh0 hF_hdr hF_p3 ?_
  have hcost_z : (rimPrepCost J.n J.m Ω.length : ℤ) =
      80 * (J.m : ℤ) + 180 * (Ω.length : ℤ) + 475 * ((J.n : ℤ) + 1) + 750 * (F₀.m : ℤ) + 1240 := by
    have : rimPrepCost J.n J.m Ω.length = 80 * J.m + 180 * Ω.length + 475 * (J.n + 1) + 750 * F₀.m + 1240 := by
      unfold rimPrepCost; rw [hF0_m]
    exact_mod_cast this
  have hFn_z : (F₀.n : ℤ) = (J.n : ℤ) + 1 := by exact_mod_cast hF0_n
  have hShn_z : (G_simp.n : ℤ) = (F₀.n : ℤ) := by exact_mod_cast hSh_n
  have hShm_z : (G_simp.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hmSh0
  have hst_z : (start (incNbrList G_simp) G_simp.n : ℤ) = 2 * (G_simp.m : ℤ) := by
    have : start (incNbrList G_simp) G_simp.n = 2 * G_simp.m := by rw [start_incNbrList_eq hSh_s.1]; wr_linarith only
    exact_mod_cast this
  dsimp only [sInc0, sShad0, sIncS]
  unfold incBuildCost simpleShadowCost bfsCost
  push_cast
  wr_linarith only [hcost_z, hFn_z, hShn_z, hShm_z, hst_z]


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

private lemma rimPostWidth_tail {w : ℕ} {C_wt : ℕ → ℕ} {P : Program}
    {extTdP buildQP : ℕ}
    (hTd : Meets w P extTdP (extendTreeDecompSpec w))
    (hBQ : Meets w P buildQP (buildRimQuerySpec w))
    {J : Graph} {Ω : List ℕ} {F₀ F₀_simp F_res G_simp : Graph} {V_F : Finset ℕ}
    {alive : List ℕ} {D : TreeDecomp}
    {kDyn r a f0Ptr oS nbS alivePtr h fResLen p10 p11 p12 hp13 p sIncR sShadR wtB rem13 : ℕ}
    {c : ℤ} {F_hdr9 F_in : Assn}
    (hS : (Society.mk J Ω).IsValid) (hSh_s : F₀_simp.IsSimple)
    (hSh_n : F₀_simp.n = F₀.n) (hSh_adj : F₀_simp.adj = F₀.adj)
    (hal_len : alive.length = F₀.n)
    (hal_bin : ∀ v < F₀.n, alive.getD v 0 = 0 ∨ alive.getD v 0 = 1)
    (haF : a + (Society.mk J Ω).encode.length < 2 ^ w)
    (hf0F : f0Ptr + F₀.encode.length < 2 ^ w)
    (hoSF : oS + F₀.n + 1 < 2 ^ w)
    (hnbSF : nbS + 2 * F₀_simp.m < 2 ^ w)
    (halF : alivePtr + F₀.n < 2 ^ w)
    (hhF : h + rimPostWidthSpace J.n F₀.m wtB + r < 2 ^ w)
    (hm2F : 2 * F₀_simp.m + 1 < 2 ^ w) (hw6 : 6 < 2 ^ w)
    (hF0_def : rimAugGraph J Ω = F₀)
    (hF0_n : F₀.n = J.n + 1) (hF0m_le : F₀.m ≤ 3 * (Society.mk J Ω).size)
    (hVF_def : aliveFinset alive F₀.n = V_F)
    (hFres_def : residualGraph F₀ V_F = F_res)
    (hwtB_def : C_wt kDyn * (4 * (Society.mk J Ω).size + 2) = wtB)
    (hSimp_n : G_simp.n = F₀.n) (hSimp_adj : G_simp.adj = F_res.adj)
    (hD_td : D.IsTreeDecomposition G_simp)
    (hD_w : ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound kDyn)
    (hp10_def : h + 9 + (2 + 2 * F₀.m) = p10)
    (hp11_def : p10 + sIncR = p11) (hp12_def : p11 + sShadR = p12)
    (hwt_p_ge : p12 + 2 ≤ p) (hwt_p_le : p + D.encode.length ≤ hp13)
    (hhp13_end : hp13 + rem13 ≤ h + rimPostWidthSpace J.n F₀.m wtB)
    (hrem13_lb : 4 + 3 * D.encode.length + (7 + 4 * F₀.m + 5 * J.n) ≤ rem13)
    (hD_enc_le : D.encode.length ≤ wtB)
    (hF_hdr9 : Assn.free h 9 = packAssn F_hdr9)
    (hF_in : Assn.list a (Society.mk J Ω).encode * Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
      Assn.list f0Ptr F₀.encode * Assn.list alivePtr alive = packAssn F_in)
    (hc : 0 ≤ c - ↑(120 * D.encode.length + 120) - 24 - ↑(buildRimQueryCost J Ω F₀_simp) - 30 - 56 - 20) :
    SE w P ["a", "f0Ptr", "oS", "nbS", "alivePtr", "kDyn", "h", "n0", "m0", "fResPtr", "fResLen",
            "hp10", "mRes", "hp11", "oR", "nbR", "ebR", "hp12", "mSimp", "fSimpLen", "hp13",
            "tdEncPtr", "tdEncLen", "hp14", "kBags", "boAddr", "beAddr", "teAddr", "hp15",
            "mSurv", "eAddr", "vlAddr", "elAddr", "origAddr"]
      [a, f0Ptr, oS, nbS, alivePtr, kDyn, h, F₀.n, F₀.m, h + 9, fResLen, p10, F_res.m, p11, p10,
       p10 + F_res.n + 1, p10 + F_res.n + 1 + (F_res.m + F_res.m), p12, G_simp.m,
       G_simp.encode.length, hp13, p, D.encode.length, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      c [packAssn F_in, packAssn F_hdr9, Assn.block (h + 9) (2 + 2 * F₀.m + sIncR + sShadR),
         (p12 ↦ p), (p12 + 1 ↦ D.encode.length), Assn.block (p12 + 2) (p - (p12 + 2)),
         Assn.list p D.encode, Assn.block (p + D.encode.length) (hp13 - (p + D.encode.length)),
         Assn.free hp13 (rem13 + r)]
      (Stmt.call 23 extTdP [Expr.reg 21, Expr.reg 22, Expr.reg 7, Expr.reg 20] ;;
       loadHdrStmt 20 0 [24, 25, 26, 27]
         (Stmt.call 28 buildQP [Expr.reg 0, Expr.reg 1, Expr.reg 2, Expr.reg 3, Expr.reg 4, Expr.reg 23] ;;
          loadHdrStmt 23 0 [29, 30, 31, 32, 33]
            (storeHdrStmt 6 0 [24, 25, 26, 27, 29, 30, 31, 32, 33] (.ret (.reg 28)))))
      (fun o _ => (rimPostWidthSpec w C_wt).post
        { S := { graph := J, sites := Ω }, F₀_simp := F₀_simp, alive := alive, kDyn := kDyn, r := r }
        [a, f0Ptr, oS, nbS, alivePtr, kDyn, h] o.value) := by
  have hN_def : (Society.mk J Ω).size = J.n + J.m := rfl
  have hsp_def : rimPostWidthSpace J.n F₀.m wtB = 7 * J.n + 13 * F₀.m + 4 * wtB + 27 := rfl
  -- 5. `hp14 := extTdP(tdEncPtr, tdEncLen, n0, hp13)`
  let sTd := extendTDSpace D.encode.length
  have hsTd_eq : sTd = 4 + 3 * D.encode.length := rfl
  obtain ⟨rem14, hrem14⟩ := MinorDecomp.Wram.exists_split_add (A := rem13) (B := sTd)
    (by wr_linarith only [hrem13_lb, hsTd_eq])
  rw [show rem13 + r = sTd + (rem14 + r) by wr_linarith only [hrem14]]
  sep_step from (D, F₀.n, rem14 + r)
  clear hTd
  let p14 := hp13 + sTd
  have hp14_end : p14 + rem14 ≤ h + rimPostWidthSpace J.n F₀.m wtB := by
    dsimp only [p14]; wr_linarith only [hhp13_end, hrem14]
  rw [show hp14 = p14 from hhp14]
  -- Fold `[p12, hp13)` into `Assn.block (h + 9) (hp13 - (h + 9))`
  sep_apply wtOut_le_block hwt_p_ge hwt_p_le
  have hp12_le_hp13 : p12 ≤ hp13 := by wr_linarith only [hwt_p_ge, hwt_p_le]
  sep_apply block_merge_le (a := h + 9) (b := p12) (c := hp13)
    (n := 2 + 2 * F₀.m + sIncR + sShadR) (by wr_linarith only [hp10_def, hp11_def, hp12_def]) hp12_le_hp13
  -- Load 4 words `kBags, boAddr, beAddr, teAddr` from `hp13 .. hp13 + 3` in ONE `se_load_hdr` step!
  have hD'_eq : D.addVertexAll F₀.n = D.addVertexAll (freshHub J) := by rw [hF0_n]; rfl
  have hD'_k_le : (D.addVertexAll (freshHub J)).k + 1 ≤ D.encode.length := by rwa [← hD'_eq]
  have hD'_bag_le : bagTotalSize (D.addVertexAll (freshHub J)) ≤ D.encode.length := by rwa [← hD'_eq]
  have hD'_te_le : 2 * (D.addVertexAll (freshHub J)).treeEdges.length ≤ D.encode.length := by rwa [← hD'_eq]
  have hds_raw : decompSize (D.addVertexAll (freshHub J)) ≤ 2 * D.encode.length :=
    decompSize_addVertexAll_le D (freshHub J)
  obtain ⟨D', hD'_def⟩ : ∃ D', D.addVertexAll (freshHub J) = D' := ⟨_, rfl⟩
  rw [hD'_eq]
  rw [hD'_def] at hD'_k_le hD'_bag_le hD'_te_le hds_raw ⊢
  let boA := hp13 + 4
  let beA := boA + D.encode.length
  let teA := beA + D.encode.length
  sep_apply (list4_eq_pts hp13 D'.k boA beA teA).symm
  refine se_pull_list4 (a := hp13) (v0 := D'.k) (v1 := boA) (v2 := beA) (v3 := teA)
    (Hs' := [packAssn F_in, packAssn F_hdr9, Assn.block (h + 9) (hp13 - (h + 9)),
      Assn.list boA (bagOffsets D'), Assn.block (boA + (D'.k + 1)) (D.encode.length - (D'.k + 1)),
      Assn.list beA D'.bags.flatten, Assn.block (beA + bagTotalSize D') (D.encode.length - bagTotalSize D'),
      Assn.list teA (edgeCells D'.treeEdges),
      Assn.block (teA + 2 * D'.treeEdges.length) (D.encode.length - 2 * D'.treeEdges.length),
      Assn.free p14 (rem14 + r)])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; dsimp only [boA, beA, teA, p14]; ac_rfl) ?_
  refine se_load_hdr (rBase := 20) (a := hp13) (off := 0) (ds := [24, 25, 26, 27])
    (vs := [D'.k, boA, beA, teA]) rfl (by decide) rfl
    (by simp only [List.length_cons, List.length_nil]; decide)
    (show hp13 + 0 + 4 < 2 ^ w by dsimp only [p14] at hp14_end; wr_linarith only [hhF, hp14_end, hsTd_eq]) ?_
  dsimp only [setRegs, List.set, List.length_cons, List.length_nil, Nat.add_zero]
  -- Fold `Assn.list hp13 [..]` into `Assn.block hp13 4` and merge into `Assn.block (h + 9) (hp13 - (h + 9) + 4)`
  sep_apply Assn.list_le_block (a := hp13) (l := [D'.k, boA, beA, teA]) (n := 4) rfl
  have hh9_le_hp13 : h + 9 ≤ hp13 := by wr_linarith only [hp10_def, hp11_def, hp12_def, hp12_le_hp13]
  sep_apply block_merge_eq (a := h + 9) (b := hp13) (n := hp13 - (h + 9)) (m := 4)
    (by have := Nat.add_sub_of_le hh9_le_hp13; wr_linarith only [this])
  obtain ⟨F_td, hF_td⟩ := pack_exists
    (Assn.block (h + 9) (hp13 - (h + 9) + 4) *
     (Assn.list boA (bagOffsets D') * Assn.list beA D'.bags.flatten * Assn.list teA (edgeCells D'.treeEdges)) *
     Assn.block (boA + (D'.k + 1)) (D.encode.length - (D'.k + 1)) *
     Assn.block (beA + bagTotalSize D') (D.encode.length - bagTotalSize D') *
     Assn.block (teA + 2 * D'.treeEdges.length) (D.encode.length - 2 * D'.treeEdges.length))
  sep_apply hF_td
  sep_apply hF_in.symm
  -- 6. `hp15 := buildQP(a, f0Ptr, oS, nbS, alivePtr, hp14)`
  let sBQ := buildRimQuerySpace J Ω
  have hsBQ_eq : sBQ = 7 + 4 * F₀.m + 5 * J.n := by unfold sBQ buildRimQuerySpace; rw [hF0_def]
  obtain ⟨rem15, hrem15⟩ := MinorDecomp.Wram.exists_split_add (A := rem14) (B := sBQ)
    (by wr_linarith only [hrem13_lb, hrem14, hsTd_eq, hsBQ_eq])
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
  let p15 := p14 + sBQ
  have hp15_end : p15 + rem15 ≤ h + rimPostWidthSpace J.n F₀.m wtB := by
    dsimp only [p15]; wr_linarith only [hp14_end, hrem15]
  rw [show hp15 = p15 from hhp15]
  have hD'_td_w := extendTreeDecomp_isValid hS (by rw [hF0_def]; exact hSimp_n)
    (by rw [hSimp_adj, ← hFres_def, ← hVF_def, ← hF0_def]) hD_td hD_w
  obtain ⟨hD'_td, hD'_w⟩ := hD'_td_w
  have hsurv_le : (survivingRimEdges J Ω V_F).length ≤ F₀.m := by rwa [← hVF_def, ← hF0_def]
  have hLm_eq : (rimQueryLabelled J Ω V_F).graph.m = (survivingRimEdges J Ω V_F).length + J.n := by
    rwa [← hVF_def, ← hF0_def]
  have hLn_raw : (rimQueryLabelled J Ω V_F).graph.n = J.n + 2 := rfl
  obtain ⟨L, hL_def⟩ : ∃ L, rimQueryLabelled J Ω V_F = L := ⟨_, rfl⟩
  obtain ⟨mSurv, hmSurv_def⟩ : ∃ mSurv, (survivingRimEdges J Ω V_F).length = mSurv := ⟨_, rfl⟩
  obtain ⟨survVals, hsurvVals_def⟩ : ∃ sv, List.map Fin.val (survivingRimEdges J Ω V_F) = sv := ⟨_, rfl⟩
  have hVF_raw : aliveFinset alive (rimAugGraph J Ω).n = V_F := by rw [hF0_def]; exact hVF_def
  have hF0_m_raw : (rimAugGraph J Ω).m = F₀.m := congrArg Graph.m hF0_def
  sep_apply (show Assn.list f0Ptr (rimAugGraph J Ω).encode = Assn.list f0Ptr F₀.encode by rw [hF0_def])
  sep_apply (show Assn.adj oS nbS (rimAugGraph J Ω).n (incNbrList F₀_simp) = Assn.adj oS nbS F₀.n (incNbrList F₀_simp) by rw [hF0_def])
  rw [hVF_raw] at hD'_td ⊢
  rw [hmSurv_def] at hsurv_le hLm_eq ⊢
  rw [hsurvVals_def, hF0_m_raw]
  rw [hD'_def] at hD'_td hD'_w
  rw [hL_def] at hD'_td hLm_eq hLn_raw ⊢
  let mMax := F₀.m + J.n
  let eA := p14 + 5
  let vlA := eA + mMax + mMax
  let elA := vlA + J.n + 2
  let origA := elA + mMax
  -- Load 5 words `mSurv, eAddr, vlAddr, elAddr, origAddr` from `p14 .. p14 + 4` in ONE `se_load_hdr` step!
  sep_apply (list5_eq_pts p14 mSurv eA vlA elA origA).symm
  refine se_pull_list5 (a := p14) (v0 := mSurv) (v1 := eA) (v2 := vlA) (v3 := elA) (v4 := origA)
    (Hs' := [packAssn F_hdr9, packAssn F_td,
      Assn.list a (Society.mk J Ω).encode, Assn.list f0Ptr F₀.encode,
      Assn.adj oS nbS F₀.n (incNbrList F₀_simp), Assn.list alivePtr alive,
      Assn.list eA (edgeCells L.graph.edges), Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m),
      Assn.list vlA L.vLabel, Assn.list elA L.eLabel, Assn.block (elA + L.graph.m) (mMax - L.graph.m),
      Assn.list origA survVals, Assn.block (origA + mSurv) (F₀.m - mSurv),
      Assn.block (origA + F₀.m) J.n, Assn.free p15 (rem15 + r)])
    (by simp only [List.prod_cons, List.prod_nil, mul_one]; dsimp only [mMax, eA, vlA, elA, origA, p15]; ac_rfl) ?_
  refine se_load_hdr (rBase := 23) (a := p14) (off := 0) (ds := [29, 30, 31, 32, 33])
    (vs := [mSurv, eA, vlA, elA, origA]) rfl (by decide) rfl
    (by simp only [List.length_cons, List.length_nil]; decide)
    (show p14 + 0 + 5 < 2 ^ w by dsimp only [p15] at hp15_end; wr_linarith only [hhF, hp15_end, hsBQ_eq]) ?_
  dsimp only [setRegs, List.set, List.length_cons, List.length_nil, Nat.add_zero]
  sep_apply Assn.list_le_block (a := p14) (l := [mSurv, eA, vlA, elA, origA]) (n := 5) rfl
  obtain ⟨F_all, hF_all⟩ := pack_exists
    (packAssn F_td *
     (Assn.list a (Society.mk J Ω).encode * Assn.list f0Ptr F₀.encode *
      Assn.adj oS nbS F₀.n (incNbrList F₀_simp) * Assn.list alivePtr alive) *
     (Assn.list eA (edgeCells L.graph.edges) * Assn.list vlA L.vLabel * Assn.list elA L.eLabel) *
     Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) *
     Assn.block (elA + L.graph.m) (mMax - L.graph.m) *
     Assn.block p14 5 *
     (Assn.block (origA + mSurv) (F₀.m - mSurv) * Assn.block (origA + F₀.m) J.n) *
     Assn.list origA survVals *
     Assn.free p15 (rem15 + r))
  sep_apply hF_all
  sep_apply hF_hdr9.symm
  apply se_swap_head
  -- Store 9-word header at `h .. h + 8` and `return hp15` in ONE `se_store_hdr_ret` step!
  refine se_store_hdr_ret (rBase := 6) (h := h) (rRet := 28) (rs := [24, 25, 26, 27, 29, 30, 31, 32, 33])
    rfl (show h + 9 < 2 ^ w by wr_linarith only [hhF, hsp_def]) ?_
  dsimp only [List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.prod_cons, List.prod_nil, rimPostWidthSpec, Outcome.value]
  have hF0_enc_raw : (rimAugGraph J Ω).encode = F₀.encode := congrArg Graph.encode hF0_def
  have hF0_n_raw : (rimAugGraph J Ω).n = F₀.n := congrArg Graph.n hF0_def
  rw [mul_one, hVF_raw, hmSurv_def, hsurvVals_def, hF0_m_raw, hF0_n_raw, hF0_enc_raw, hL_def, hwtB_def]
  have hpw_tot : p15 ≤ h + rimPostWidthSpace J.n F₀.m wtB := by wr_linarith only [hp15_end]
  have hg_pre : Assn.block (h + 9) (hp13 - (h + 9) + 4) = Assn.block (h + 9) (boA - (h + 9)) := by
    congr 1; have := Nat.add_sub_of_le hh9_le_hp13
    exact (Nat.sub_eq_of_eq_add (by dsimp only [boA]; wr_linarith only [this])).symm
  have hg_te :
      Assn.block (teA + 2 * D'.treeEdges.length) (D.encode.length - 2 * D'.treeEdges.length) *
      Assn.block p14 5 =
      Assn.block (teA + 2 * D'.treeEdges.length) (eA - (teA + 2 * D'.treeEdges.length)) := by
    have hte_sum : 2 * D'.treeEdges.length + (D.encode.length - 2 * D'.treeEdges.length) = D.encode.length :=
      Nat.add_sub_of_le hD'_te_le
    rw [block_merge_eq (by dsimp only [p14, teA, beA, boA]; wr_linarith only [hsTd_eq, hte_sum])]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [eA, p14, teA, beA, boA]; wr_linarith only [hsTd_eq, hte_sum])).symm
  have hg_orig :
      Assn.block (origA + mSurv) (F₀.m - mSurv) * Assn.block (origA + F₀.m) J.n =
      Assn.block (origA + mSurv) (p15 - (origA + mSurv)) := by
    have hms_sum : mSurv + (F₀.m - mSurv) = F₀.m := Nat.add_sub_of_le hsurv_le
    rw [block_merge_eq (by wr_linarith only [hms_sum])]
    congr 1
    exact (Nat.sub_eq_of_eq_add (by dsimp only [p15, origA, elA, vlA, eA, mMax]; wr_linarith only [hsBQ_eq, hms_sum])).symm
  have hbqIn_le : bagQueryInputSize L D' ≤ 5 * (Society.mk J Ω).size + 2 * wtB + 5 := by
    unfold bagQueryInputSize
    wr_linarith only [hLn_raw, hLm_eq, hsurv_le, hF0m_le, hN_def, hds_raw, hD_enc_le]
  have hgapP : h + 9 ≤ boA ∧ boA + (D'.k + 1) ≤ beA ∧ beA + bagTotalSize D' ≤ teA ∧
      teA + 2 * D'.treeEdges.length ≤ eA ∧ eA + 2 * L.graph.m ≤ vlA ∧
      vlA + L.graph.n ≤ elA ∧ elA + L.graph.m ≤ origA ∧ origA + mSurv ≤ p15 :=
    ⟨by dsimp only [boA]; wr_linarith only [hh9_le_hp13],
     by dsimp only [beA]; wr_linarith only [hD'_k_le],
     by dsimp only [teA]; wr_linarith only [hD'_bag_le],
     by dsimp only [eA, p14, teA, beA, boA]; wr_linarith only [hsTd_eq, hD'_te_le],
     by dsimp only [vlA, mMax]; wr_linarith only [hLm_eq, hsurv_le],
     by dsimp only [elA]; wr_linarith only [hLn_raw],
     by dsimp only [origA, mMax]; wr_linarith only [hLm_eq, hsurv_le],
     by dsimp only [p15, origA, elA, vlA, eA, mMax]; wr_linarith only [hsBQ_eq, hsurv_le]⟩
  have hvl_gap : Assn.block (vlA + L.graph.n) (elA - (vlA + L.graph.n)) = 1 := by
    rw [Nat.sub_eq_zero_of_le (by dsimp only [elA]; wr_linarith only [hLn_raw]), Assn.block_zero]
  have hfold_gap :
      Assn.list h [D'.k, boA, beA, teA, mSurv, eA, vlA, elA, origA] *
      Assn.block (h + 9) (boA - (h + 9)) *
      Assn.block (boA + (D'.k + 1)) (D.encode.length - (D'.k + 1)) *
      Assn.block (beA + bagTotalSize D') (D.encode.length - bagTotalSize D') *
      Assn.block (teA + 2 * D'.treeEdges.length) (eA - (teA + 2 * D'.treeEdges.length)) *
      Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) *
      Assn.block (elA + L.graph.m) (mMax - L.graph.m) *
      Assn.block (origA + mSurv) (p15 - (origA + mSurv)) =
      rimPostWidthGapAssn h D'.k boA beA teA mSurv eA vlA elA origA p15 L D' := by
    unfold rimPostWidthGapAssn
    rw [list9_eq_pts, Assn.pure_of_holds hgapP, mul_one, hvl_gap, mul_one,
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
      (Assn.list eA (edgeCells L.graph.edges) * Assn.list vlA L.vLabel * Assn.list elA L.eLabel) *
      (Assn.list boA (bagOffsets D') * Assn.list beA D'.bags.flatten * Assn.list teA (edgeCells D'.treeEdges)) =
      bagQueryInputAssn eA vlA elA boA beA teA L D' := by
    unfold bagQueryInputAssn; ac_rfl
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a (Assn.le_iSup_of f0Ptr (Assn.le_iSup_of oS
    (Assn.le_iSup_of nbS (Assn.le_iSup_of alivePtr (Assn.le_iSup_of h
      (Assn.le_iSup_of boA (Assn.le_iSup_of beA (Assn.le_iSup_of teA
        (Assn.le_iSup_of eA (Assn.le_iSup_of vlA (Assn.le_iSup_of elA
          (Assn.le_iSup_of origA (Assn.le_iSup_of D' le_rfl)))))))))))))) le_rfl)
  have hpost_p :
      [a, f0Ptr, oS, nbS, alivePtr, kDyn, h] = [a, f0Ptr, oS, nbS, alivePtr, kDyn, h] ∧
      h + 9 ≤ p15 ∧ p15 ≤ h + rimPostWidthSpace J.n F₀.m wtB ∧
      D'.IsTreeDecomposition L.graph ∧
      Mso.WidthAtMost D' (widthTestBound kDyn) ∧
      bagQueryInputSize L D' ≤ 5 * (Society.mk J Ω).size + 2 * wtB + 5 ∧
      mSurv ≤ F₀.m ∧ L.graph.m = mSurv + J.n ∧
      boA + (D'.k + 1) ≤ p15 ∧
      beA + bagTotalSize D' ≤ p15 ∧
      teA + 2 * D'.treeEdges.length ≤ p15 ∧
      eA + 2 * L.graph.m ≤ p15 ∧
      vlA + L.graph.n ≤ p15 ∧
      elA + L.graph.m ≤ p15 ∧
      origA + mSurv ≤ p15 :=
    ⟨rfl, by dsimp only [p15, p14]; wr_linarith only [hh9_le_hp13], hpw_tot, hD'_td, hD'_w, hbqIn_le,
     hsurv_le, hLm_eq,
     by dsimp only [p15, p14, boA]; wr_linarith only [hsTd_eq, hD'_k_le],
     by dsimp only [p15, p14, beA, boA]; wr_linarith only [hsTd_eq, hD'_bag_le],
     by dsimp only [p15, p14, teA, beA, boA]; wr_linarith only [hsTd_eq, hD'_te_le],
     by dsimp only [p15, eA]; wr_linarith only [hsBQ_eq, hLm_eq, hsurv_le],
     by dsimp only [p15, vlA, eA, mMax]; wr_linarith only [hsBQ_eq, hLn_raw],
     by dsimp only [p15, elA, vlA, eA, mMax]; wr_linarith only [hsBQ_eq, hLm_eq, hsurv_le],
     by dsimp only [p15, origA, elA, vlA, eA, mMax]; wr_linarith only [hsBQ_eq, hsurv_le]⟩
  rw [Assn.pure_of_holds hpost_p, one_mul]
  refine finish_with_gc_free (a := p15 + r) (n := rem15) ?_ ?_
  · refine le_of_eq ?_
    rw [← hF_all, ← hF_td, show rem15 + r = r + rem15 from Nat.add_comm rem15 r,
        Assn.free_add' p15 r rem15, rimPostWidth_ac_merge,
        hg_pre, hg_te, hg_orig, hfold_gap, hfold_bq]
  · change (0 : ℤ) ≤ _ - ↑(6 * 9 + 2)
    push_cast at hc ⊢
    wr_linarith only [hc]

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
  have hf0_0 : 0 < F₀.encode.length := by rw [graph_encode_length]; wr_omega
  have hf0_1 : 1 < F₀.encode.length := by rw [graph_encode_length]; wr_omega
  sep_step; rw [graph_encode_get0 F₀] at hn0; subst hn0
  sep_step; rw [graph_encode_get1 F₀] at hm0; subst hm0
  sep_step
  obtain ⟨sp1, hsp1⟩ := MinorDecomp.Wram.exists_split_add (A := rimPostWidthSpace J.n F₀.m wtB) (B := 9)
    (by wr_linarith only [hsp_def])
  sep_apply free_split_eq (a := h) (b := 9) (c := sp1 + r) (by wr_linarith only [hsp1])
  obtain ⟨F_hdr9, hF_hdr9⟩ := pack_exists (Assn.free h 9)
  sep_apply hF_hdr9
  obtain ⟨rem10, hrem10⟩ := MinorDecomp.Wram.exists_split_add (A := sp1) (B := 2 + 2 * F₀.m)
    (by wr_linarith only [hsp1, hsp_def])
  rw [show sp1 + r = 2 + 2 * F₀.m + (rem10 + r) by wr_linarith only [hrem10]]
  sep_step from (F₀, alive, rem10 + r)
  clear hExt
  rw [hVF_def, hFres_def] at hfResLen ⊢
  have hFres_enc_le : F_res.encode.length ≤ 2 + 2 * F₀.m := by wr_linarith only [hFres_enc, hFres_m_le]
  obtain ⟨F_in, hF_in⟩ := pack_exists
    (Assn.list a (Society.mk J Ω).encode * Assn.adj oS nbS F₀.n (incNbrList F₀_simp) *
     Assn.list f0Ptr F₀.encode * Assn.list alivePtr alive)
  sep_apply hF_in
  let p10 := h + 9 + (2 + 2 * F₀.m)
  have hp10_end : p10 + rem10 = h + rimPostWidthSpace J.n F₀.m wtB := by dsimp only [p10]; wr_linarith only [hsp1, hrem10]
  sep_step
  rw [show hp10 = p10 by dsimp only [p10]; wr_linarith only [hhp10]]
  have hfres_1 : 1 < F_res.encode.length := by wr_linarith only [hFres_enc]
  sep_step; rw [graph_encode_get1 F_res] at hmRes; subst hmRes
  let sIncR := F_res.n + 1 + (F_res.m + F_res.m) + (F_res.m + F_res.m)
  obtain ⟨rem11, hrem11⟩ := MinorDecomp.Wram.exists_split_add (A := rem10) (B := sIncR)
    (by dsimp only [sIncR]; wr_linarith only [hsp1, hrem10, hsp_def, hFres_n, hFres_m_le, hF0_n])
  sep_apply free_split_eq (a := p10) (b := sIncR) (c := rem11 + r) (by wr_linarith only [hrem11])
  apply se_pull_free_to_tank (a := p10) (n := sIncR)
  have hincR_g : h + 9 + 1 + 1 < 2 ^ w := by wr_linarith only [hhF, hsp_def]
  have hincR_h : p10 + F_res.n + 1 + (F_res.m + F_res.m) + (F_res.m + F_res.m) < 2 ^ w := by
    dsimp only [sIncR] at hrem11; wr_linarith only [hhF, hp10_end, hrem11]
  sep_step from (F_res, 0)
  clear hInc' hincR_g hincR_h
  sep_apply MinorDecomp.tank_zero_eq_one
  let p11 := p10 + sIncR
  have hp11_end : p11 + rem11 = h + rimPostWidthSpace J.n F₀.m wtB := by dsimp only [p11]; wr_linarith only [hp10_end, hrem11]
  rw [show hp11 = p11 by dsimp only [p11, sIncR]; wr_linarith only [hhp11]]
  sep_apply fres_blk_le hFres_enc_le
  have hnbR_w1 : p10 + F₀.n < 2 ^ w := by dsimp only [p11, sIncR] at hp11_end; wr_linarith only [hhF, hp11_end, hFres_n]
  have hnbR_w2 : p10 + F₀.n + 1 < 2 ^ w := by dsimp only [p11, sIncR] at hp11_end; wr_linarith only [hhF, hp11_end, hFres_n]
  have hebR_w1 : p10 + F₀.n + 1 + F_res.m < 2 ^ w := by dsimp only [p11, sIncR] at hp11_end; wr_linarith only [hhF, hp11_end, hFres_n]
  have hebR_w2 : p10 + F₀.n + 1 + F_res.m + F_res.m < 2 ^ w := by dsimp only [p11, sIncR] at hp11_end; wr_linarith only [hhF, hp11_end, hFres_n]
  sep_step; sep_step; sep_step
  clear hnbR_w1 hnbR_w2 hebR_w1 hebR_w2
  have hnbR_eq : nbR = p10 + F_res.n + 1 := by wr_linarith only [hnbR, hFres_n]
  have hebR_eq : ebR = p10 + F_res.n + 1 + (F_res.m + F_res.m) := by wr_linarith only [hebR, hnbR_eq]
  rw [hnbR_eq, hebR_eq]
  let sShadR := 1 + 1 + (F_res.m + F_res.m) + F_res.m + F_res.n
  obtain ⟨rem12, hrem12⟩ := MinorDecomp.Wram.exists_split_add (A := rem11) (B := sShadR)
    (by dsimp only [sIncR, sShadR] at hrem11 ⊢; wr_linarith only [hsp1, hrem10, hrem11, hsp_def, hFres_n, hFres_m_le, hF0_n])
  sep_apply free_split_eq (a := p11) (b := sShadR) (c := rem12 + r) (by wr_linarith only [hrem12])
  apply se_pull_free_to_tank (a := p11) (n := sShadR)
  have hshadR_fit : p11 + 1 + 1 + (F_res.m + F_res.m) + F_res.m + F_res.n < 2 ^ w := by
    dsimp only [sShadR] at hrem12; wr_linarith only [hhF, hp11_end, hrem12]
  sep_step from (F_res, 0)
  clear hShad' hshadR_fit
  sep_apply MinorDecomp.tank_zero_eq_one
  let p12 := p11 + sShadR
  have hp12_end : p12 + rem12 = h + rimPostWidthSpace J.n F₀.m wtB := by dsimp only [p12]; wr_linarith only [hp11_end, hrem12]
  rw [show hp12 = p12 by dsimp only [p12, sShadR]; wr_linarith only [hhp12]]
  sep_apply incAssn_le_block hFres_val
  sep_apply block_merge_eq (a := h + 9) (b := p10) (n := 2 + 2 * F₀.m) (m := sIncR) rfl
  sep_apply simpleShadowAssn_unfold p11 F_res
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
  have hfsimp_1 : 1 < G_simp.encode.length := by wr_linarith only [hSimp_enc]
  sep_step; rw [graph_encode_get1 G_simp] at hmSimp; subst hmSimp
  sep_step
  rw [show fSimpLen = G_simp.encode.length by wr_linarith only [hfSimpLen, hSimp_enc]]
  let wtUsed := C_wt kDyn * (G_simp.size + 1)
  obtain ⟨rem13, hrem13⟩ := MinorDecomp.Wram.exists_split_add (A := rem12) (B := wtUsed)
    (by dsimp only [sIncR, sShadR, wtUsed] at hrem11 hrem12 ⊢; wr_linarith only [hsp1, hrem10, hrem11, hrem12, hsp_def, hFres_n, hFres_m_le, hF0_n, hwt_budget_le])
  rw [show rem12 + r = wtUsed + (rem13 + r) by wr_linarith only [hrem13]]
  have hwt_a_fit : p11 + G_simp.encode.length < 2 ^ w := by
    dsimp only [p12, sShadR] at hp12_end; wr_linarith only [hhF, hp12_end, hSimp_enc, hmShR]
  have hwt_h_fit : p12 + C_wt kDyn * (G_simp.size + 1) + (rem13 + r) < 2 ^ w := by
    dsimp only [wtUsed] at hrem13; wr_linarith only [hhF, hp12_end, hrem13]
  sep_step from (kDyn, G_simp, rem13 + r)
  clear hWt hwt_a_fit hwt_h_fit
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
  sep_apply simpleShadow_parts_le_block hShR hmShR
  sep_apply block_merge_eq (a := h + 9) (b := p11) (n := 2 + 2 * F₀.m + sIncR) (m := sShadR)
    (by dsimp only [p11, p10]; wr_linarith only)
  sep_step; sep_step
  have hwtW_len : (widthTestWords (some D)).length = D.encode.length := rfl
  have hwt_p_ge : p12 + 2 ≤ p := by assumption
  have hwt_p_le : p + D.encode.length ≤ hp13 := by assumption
  have hwt_hp_le : hp13 ≤ p12 + C_wt kDyn * (G_simp.size + 1) := by assumption
  have hhp13_end : hp13 + rem13 ≤ h + rimPostWidthSpace J.n F₀.m wtB := by
    dsimp only [wtUsed] at hrem13; wr_linarith only [hwt_hp_le, hp12_end, hrem13]
  have hD_enc_le : D.encode.length ≤ wtB := by
    wr_linarith only [hwt_budget_le, hwt_p_ge, hwt_p_le, hwt_hp_le]
  have hrem13_lb : 4 + 3 * D.encode.length + (7 + 4 * F₀.m + 5 * J.n) ≤ rem13 := by
    dsimp only [sIncR, sShadR, wtUsed] at hrem11 hrem12 hrem13
    wr_linarith only [hsp1, hrem10, hrem11, hrem12, hrem13, hsp_def, hFres_n, hFres_m_le, hF0_n, hwt_budget_le, hD_enc_le]
  rw [show tdEncLen = D.encode.length from htdEncLen]
  refine rimPostWidth_tail hTd hBQ hS hSh_s hSh_n hSh_adj hal_len hal_bin haF hf0F hoSF hnbSF halF
    hhF hm2F hw6 hF0_def hF0_n hF0m_le hVF_def hFres_def rfl hSimp_n hSimp_adj hD_td hD_w rfl rfl rfl
    hwt_p_ge hwt_p_le hhp13_end hrem13_lb hD_enc_le hF_hdr9 hF_in ?_
  have hwt_z : (C_wt kDyn : ℤ) * ((G_simp.size : ℤ) + 1) ≤ (wtB : ℤ) := by exact_mod_cast hwt_budget_le
  have hDenc_z : (D.encode.length : ℤ) ≤ (wtB : ℤ) := by exact_mod_cast hD_enc_le
  have hFres_n_z : (F_res.n : ℤ) = (F₀.n : ℤ) := by exact_mod_cast hFres_n
  have hFres_m_z : (F_res.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hFres_m_le
  have hF0n_z : (F₀.n : ℤ) = (J.n : ℤ) + 1 := by exact_mod_cast hF0_n
  have hShm_z : (F₀_simp.m : ℤ) ≤ (F₀.m : ℤ) := by exact_mod_cast hSh_m
  have hcost_z : (rimPostWidthCost J.n F₀.m Ω.length wtB : ℤ) =
      330 * (J.n : ℤ) + 870 * (F₀.m : ℤ) + 200 * (Ω.length : ℤ) + 121 * (wtB : ℤ) + 1300 := rfl
  have hbq_z : (buildRimQueryCost J Ω F₀_simp : ℤ) =
      200 * ((J.n : ℤ) + (F₀.m : ℤ) + (F₀_simp.m : ℤ) + (Ω.length : ℤ) + 1) + 300 := by
    unfold buildRimQueryCost; rw [hF0_def]; push_cast; ring
  dsimp only [sIncR, sShadR]
  unfold incBuildCost simpleShadowCost
  push_cast
  wr_linarith only [hwt_z, hDenc_z, hFres_n_z, hFres_m_z, hF0n_z, hShm_z, hcost_z, hbq_z]


end MinorDecomp
