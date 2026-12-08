module

public import MinorDecomp.Rim.SweepLoop
public import MinorDecomp.Mso.Contract
public import MinorDecomp.Drivers.DecomposeContracts
public import MinorDecomp.Wram.Incidence
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Post-sweep residual extraction, tree-decomposition extension, and MSO₂ query setup

This file implements and verifies the three linear-time Word-RAM post-sweep preparation steps
between the clearing loop (`MinorDecomp/Rim/SweepLoop.lean`) and the final `BagQuery` call of
Theorem 9.1 (Section 9; Section 11) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **`extractResidual`**: extracts `(residualGraph F₀ V_F).encode` from `F₀.encode` and the
   `0`/`1` array `alive` returned by `clearingSweep` in `O(F₀.m + 1)` time.
2. **`extendTreeDecomp`**: decodes the `WidthTest` output `D.encode` on the simple shadow
   `F_simp` of `residualGraph F₀ V_F` into the flat `BagQuery` layout `(bagOffsets, bags.flatten,
   edgeCells treeEdges)` for `D' = D.addVertexAll (freshHub J)` in `O(D.encode.length + 1)` time,
   and proves `D'.IsTreeDecomposition (rimQueryLabelled J Ω V_F).graph` and
   `Mso.WidthAtMost D' (widthTestBound k_dyn)`.
3. **`buildRimQuery`**: builds the exact `BagQuery` labelled-graph arrays `(eAddr, vlAddr, elAddr)`
   for `rimQueryLabelled J Ω V_F` together with the surviving-edge map `origAddr` (`rimQueryEdgeOrig`)
   in `O(|J| + |Ω| + |F₀_simp| + 1)` time.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Mso MinorDecomp.Wram

/-! ## Pure helpers for `extendTreeDecomp` and `buildRimQuery` -/

public section

/-- Extending a tree decomposition `D` of any simple shadow `F_simp` of `residualGraph (rimAugGraph J Ω) V_F`
by adding `freshHub J = J.n + 1` to every bag gives a valid tree decomposition of
`(rimQueryLabelled J Ω V_F).graph` of width at most `widthTestBound k_dyn`. -/
theorem extendTreeDecomp_isValid {J : Graph} {Ω : List ℕ} {V_F : Finset ℕ} {F_simp : Graph}
    {D : TreeDecomp} {k_dyn : ℕ}
    (hS : (Society.mk J Ω).IsValid)
    (hFn : F_simp.n = (rimAugGraph J Ω).n)
    (hFadj : F_simp.adj = (residualGraph (rimAugGraph J Ω) V_F).adj)
    (hD : D.IsTreeDecomposition F_simp)
    (hw : ∀ t : Fin D.k, (D.bag t).card ≤ widthTestBound k_dyn) :
    let D' := D.addVertexAll (freshHub J)
    D'.IsTreeDecomposition (rimQueryLabelled J Ω V_F).graph ∧
    Mso.WidthAtMost D' (widthTestBound k_dyn) := by
  intro D'
  have hF0_val := rimAugGraph_isValid hS
  have hFn_eq : F_simp.n = J.n + 1 := by rw [hFn, rimAugGraph_n]
  have hhub_eq : freshHub J = F_simp.n := by unfold freshHub; wr_omega
  have hk : D'.k = D.k := by simp [D', TreeDecomp.addVertexAll, TreeDecomp.k]
  have hte : D'.treeEdges = D.treeEdges := rfl
  have hbag : ∀ t (ht : t < D.k), D'.bag t = insert (freshHub J) (D.bag t) := fun t ht => by
    unfold TreeDecomp.bag D' TreeDecomp.addVertexAll
    have ht1 : t < (D.bags.map (freshHub J :: ·)).length := by simp [TreeDecomp.k] at ht ⊢; exact ht
    rw [List.getD_eq_getElem _ _ ht1, List.getElem_map, List.getD_eq_getElem _ _ ht, List.toFinset_cons]
    rfl
  let iso : D.tree ≃g D'.tree :=
    { toEquiv := finCongr hk.symm
      map_rel_iff' := fun {a b} => by
        simp only [TreeDecomp.tree, hte, finCongr_apply, Fin.val_cast]
        constructor
        · rintro ⟨hne, e, he, hJ⟩; exact ⟨fun h => hne (by subst h; rfl), e, he, hJ⟩
        · rintro ⟨hne, e, he, hJ⟩; exact ⟨fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), e, he, hJ⟩ }
  have htree' : D'.tree.IsTree := by
    have hc : D'.tree.Connected :=
      { nonempty := by obtain ⟨t0⟩ := hD.2.2.1.connected.nonempty; exact ⟨iso t0⟩
        preconnected := fun a b => by
          obtain ⟨p⟩ := hD.2.2.1.connected.preconnected (iso.symm a) (iso.symm b)
          exact ⟨(p.map iso.toHom).copy (by simp) (by simp)⟩ }
    refine ⟨hc, fun v c hc' => ?_⟩
    exact hD.2.2.1.isAcyclic (c.map iso.symm.toHom)
      (hc'.map (f := iso.symm.toHom) (fun _ _ h => iso.symm.injective h))
  refine ⟨⟨?_, hD.2.1, htree', fun h0 => by simp [rimQueryLabelled] at h0, ?_, ?_, ?_, ?_⟩, fun t => ?_⟩
  · intro e he; have := hD.1 e he; wr_omega
  · intro t v hv
    have ht : t.1 < D.k := by rw [← hk]; exact t.2
    rw [hbag t.1 ht, Finset.mem_insert] at hv
    rcases hv with rfl | hv'
    · change freshHub J < J.n + 2; unfold freshHub; wr_omega
    · have := hD.2.2.2.2.1 ⟨t.1, ht⟩ v hv'; change v < J.n + 2; wr_omega
  · intro v hv
    by_cases hvf : v = freshHub J
    · obtain ⟨t0⟩ := hD.2.2.1.connected.nonempty
      refine ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, ?_⟩
      change v ∈ D'.bag t0.1; rw [hbag t0.1 t0.2, hvf]; exact Finset.mem_insert_self ..
    · have hv_F : v < F_simp.n := by change v < J.n + 2 at hv; unfold freshHub at hvf; wr_omega
      obtain ⟨t0, ht0⟩ := hD.2.2.2.2.2.1 v hv_F
      refine ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, ?_⟩
      change v ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]; exact Finset.mem_insert_of_mem ht0
  · intro e he
    simp only [rimQueryLabelled, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, hj, rfl⟩ | ⟨v, hv, rfl⟩
    · have hj_mem : ((rimAugGraph J Ω).edge j).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge j).2 ∈ V_F := by
        classical
        simp only [survivingRimEdges, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj
        exact hj
      have hlt := hF0_val _ (List.getElem_mem j.2)
      rw [rimAugGraph_n] at hlt
      by_cases heq : ((rimAugGraph J Ω).edge j).1 = ((rimAugGraph J Ω).edge j).2
      · have h1 : ((rimAugGraph J Ω).edge j).1 < F_simp.n := by
          change ((rimAugGraph J Ω).edges[j.1]'j.2).1 < F_simp.n; wr_omega
        obtain ⟨t0, ht0⟩ := hD.2.2.2.2.2.1 _ h1
        refine ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, ?_, ?_⟩
        · change _ ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]; exact Finset.mem_insert_of_mem ht0
        · change _ ∈ D'.bag t0.1; rw [hbag t0.1 t0.2, ← heq]; exact Finset.mem_insert_of_mem ht0
      · have hF0_adj : (rimAugGraph J Ω).adj.Adj ((rimAugGraph J Ω).edge j).1 ((rimAugGraph J Ω).edge j).2 :=
          ⟨heq, (rimAugGraph J Ω).edge j, List.getElem_mem j.2, Or.inl ⟨rfl, rfl⟩⟩
        have hres_adj : (residualGraph (rimAugGraph J Ω) V_F).adj.Adj
            ((rimAugGraph J Ω).edge j).1 ((rimAugGraph J Ω).edge j).2 :=
          residualGraph_adj_iff.mpr ⟨hj_mem.1, hj_mem.2, hF0_adj⟩
        rw [← hFadj] at hres_adj
        obtain ⟨_, e', he', hJ⟩ := hres_adj
        obtain ⟨t0, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
        refine ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, ?_, ?_⟩
        · change _ ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]
          rcases hJ with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.mem_insert_of_mem (h1 ▸ ht1)
          · exact Finset.mem_insert_of_mem (h2 ▸ ht2)
        · change _ ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]
          rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Finset.mem_insert_of_mem (h2 ▸ ht2)
          · exact Finset.mem_insert_of_mem (h1 ▸ ht1)
    · obtain ⟨t0, ht0⟩ := hD.2.2.2.2.2.1 v (by wr_omega)
      refine ⟨⟨t0.1, by rw [hk]; exact t0.2⟩, ?_, ?_⟩
      · change freshHub J ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]; exact Finset.mem_insert_self ..
      · change v ∈ D'.bag t0.1; rw [hbag t0.1 t0.2]; exact Finset.mem_insert_of_mem ht0
  · intro u hu
    by_cases huf : u = freshHub J
    · subst huf
      obtain ⟨t0⟩ := htree'.connected.nonempty
      refine { nonempty := ⟨⟨t0, by
                  have ht : t0.1 < D.k := by rw [← hk]; exact t0.2
                  change freshHub J ∈ D'.bag t0.1; rw [hbag t0.1 ht]; exact Finset.mem_insert_self ..⟩⟩,
               preconnected := fun a b => ?_ }
      obtain ⟨p⟩ := htree'.connected.preconnected a.1 b.1
      let f : D'.tree →g D'.tree.induce {t : Fin D'.k | freshHub J ∈ D'.bag t.1} :=
        ⟨fun t => ⟨t, by
            have ht : t.1 < D.k := by rw [← hk]; exact t.2
            change freshHub J ∈ D'.bag t.1; rw [hbag t.1 ht]; exact Finset.mem_insert_self ..⟩,
          fun h => h⟩
      exact ⟨(p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · have hu_F : u < F_simp.n := by change u < J.n + 2 at hu; unfold freshHub at huf; wr_omega
      have hconn := hD.2.2.2.2.2.2.2 u hu_F
      have hiff : ∀ t : Fin D.k, u ∈ D'.bag (iso t).1 ↔ u ∈ D.bag t.1 := fun t => by
        have hval_iso : (iso t).1 = t.1 := by simp [iso]
        rw [hval_iso, hbag t.1 t.2, Finset.mem_insert]; exact or_iff_right huf
      refine { preconnected := ?_, nonempty := ?_ }
      · intro a b
        have ha : u ∈ D.bag (iso.symm a.1).1 := by
          have := (hiff (iso.symm a.1)).mp; rw [iso.apply_symm_apply] at this; exact this a.2
        have hb : u ∈ D.bag (iso.symm b.1).1 := by
          have := (hiff (iso.symm b.1)).mp; rw [iso.apply_symm_apply] at this; exact this b.2
        obtain ⟨p⟩ := hconn.preconnected ⟨iso.symm a.1, ha⟩ ⟨iso.symm b.1, hb⟩
        let f : D.tree.induce {t : Fin D.k | u ∈ D.bag t.1} →g
            D'.tree.induce {t : Fin D'.k | u ∈ D'.bag t.1} :=
          ⟨fun x => ⟨iso x.1, (hiff x.1).mpr x.2⟩, fun h => iso.map_rel_iff.mpr h⟩
        exact ⟨(p.map f).copy (Subtype.ext (iso.apply_symm_apply a.1)) (Subtype.ext (iso.apply_symm_apply b.1))⟩
      · obtain ⟨⟨t, ht⟩⟩ := hconn.nonempty
        exact ⟨⟨iso t, (hiff t).mpr ht⟩⟩
  · have ht_lt : t.1 < D.k := by rw [← hk]; exact t.2
    have hbt : (D.bag t.1).card ≤ widthTestBound k_dyn := hw ⟨t.1, ht_lt⟩
    change (D'.bag t.1).card ≤ widthTestBound k_dyn + 1
    rw [hbag t.1 ht_lt]
    exact (Finset.card_insert_le _ _).trans (by wr_omega)

end

/-! ## Shared list/array helpers -/

private lemma edgeCells_append (e1 e2 : List (ℕ × ℕ)) :
    edgeCells (e1 ++ e2) = edgeCells e1 ++ edgeCells e2 := by
  simp [edgeCells, List.flatMap_append]

private lemma edgeCells_singleton (u v : ℕ) :
    edgeCells [(u, v)] = [u, v] := by
  simp [edgeCells]

private lemma list_set_pad_one (pre : List ℕ) (rem x : ℕ) (hrem : 0 < rem) :
    (pre ++ List.replicate rem 0).set pre.length x =
      (pre ++ [x]) ++ List.replicate (rem - 1) 0 := by
  have hsub : rem = (rem - 1) + 1 := by wr_omega
  rw [hsub, List.replicate_succ, List.set_append]
  simp [List.append_assoc]

private lemma list_set_pad_two (pre : List ℕ) (rem u v : ℕ) (hrem : 2 ≤ rem) :
    ((pre ++ List.replicate rem 0).set pre.length u).set (pre.length + 1) v =
      (pre ++ [u, v]) ++ List.replicate (rem - 2) 0 := by
  rw [list_set_pad_one pre rem u (by wr_omega)]
  have hlen : (pre ++ [u]).length = pre.length + 1 := by simp
  rw [← hlen, list_set_pad_one (pre ++ [u]) (rem - 1) v (by wr_omega)]
  simp [List.append_assoc, Nat.sub_sub]

private lemma list_set_pad_one_at {pre : List ℕ} {idx rem x : ℕ}
    (hlen : pre.length = idx) (hrem : 0 < rem) :
    (pre ++ List.replicate rem 0).set idx x =
      (pre ++ [x]) ++ List.replicate (rem - 1) 0 := by
  subst hlen; exact list_set_pad_one pre rem x hrem

private lemma list_set_pad_two_at {pre : List ℕ} {idx rem u v : ℕ}
    (hlen : pre.length = idx) (hrem : 2 ≤ rem) :
    ((pre ++ List.replicate rem 0).set idx u).set (idx + 1) v =
      (pre ++ [u, v]) ++ List.replicate (rem - 2) 0 := by
  subst hlen; exact list_set_pad_two pre rem u v hrem

private lemma edgeCells_getElem_even (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j]'(by rw [length_edgeCells]; wr_omega) = (es[j]'hj).1 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      have hidx : (k + 1) + (k + 1) = (k + k) + 2 := by wr_omega
      have h1 : (edgeCells (e :: tl))[(k + 1) + (k + 1)]'(by rw [length_edgeCells]; simp at hj ⊢; wr_omega) =
          (edgeCells tl)[k + k]'(by rw [length_edgeCells]; wr_omega) := by
        simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
          List.getElem_cons_succ]
      rw [h1, ih hk]; rfl

private lemma edgeCells_getElem_odd (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (edgeCells es)[j + j + 1]'(by rw [length_edgeCells]; wr_omega) = (es[j]'hj).2 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e tl ih =>
    cases j with
    | zero => simp [edgeCells]
    | succ k =>
      have hk : k < tl.length := by simpa using hj
      have hidx : (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 := by wr_omega
      have h1 : (edgeCells (e :: tl))[(k + 1) + (k + 1) + 1]'(by rw [length_edgeCells]; simp at hj ⊢; wr_omega) =
          (edgeCells tl)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) := by
        simp only [edgeCells, List.flatMap_cons, List.cons_append, List.nil_append, hidx,
          List.getElem_cons_succ]
      rw [h1, ih hk]; rfl

private lemma alive_prod_ne_zero {alive : List ℕ} {n₀ u v : ℕ}
    (_hlen : alive.length = n₀) (hbin : ∀ w < n₀, alive.getD w 0 = 0 ∨ alive.getD w 0 = 1)
    (hu : u < n₀) (hv : v < n₀) :
    alive.getD u 0 * alive.getD v 0 ≠ 0 ↔
      u ∈ aliveFinset alive n₀ ∧ v ∈ aliveFinset alive n₀ := by
  simp only [aliveFinset, Finset.mem_filter, Finset.mem_range, hu, hv, true_and]
  rcases hbin u hu with hu0 | hu1 <;> rcases hbin v hv with hv0 | hv1
  · rw [hu0, hv0]; decide
  · rw [hu0, hv1]; decide
  · rw [hu1, hv0]; decide
  · rw [hu1, hv1]; decide

/-! ## Procedure 1: `extractResidual` -/

@[expose] public section

/-- Extract `(residualGraph F₀ V_F).encode` at `h` from `F₀.encode` at `f0Addr` and the `0`/`1`
array `alive` at `aliveAddr`, returning `(residualGraph F₀ V_F).encode.length`. -/
wram_def extractResidual (f0Addr, aliveAddr, h) {
  n0 := mem[f0Addr]
  m0 := mem[f0Addr + 1]
  mem[h] := n0
  outE := h + 2
  cnt := 0
  for j in 0 .. m0 {
    u := mem[f0Addr + 2 + j + j]
    v := mem[f0Addr + 2 + j + j + 1]
    au := mem[aliveAddr + u]
    av := mem[aliveAddr + v]
    ok := au * av
    if ok {
      mem[outE + cnt + cnt] := u
      mem[outE + cnt + cnt + 1] := v
      cnt := cnt + 1
    }
    skip
  }
  mem[h + 1] := cnt
  return 2 + cnt + cnt
}

/-- Specification of `extractResidual`: extracts `(residualGraph F₀ V_F).encode` in `2 + 2 * F₀.m`
words of space and `100 * F₀.m + 60` steps, returning `(residualGraph F₀ V_F).encode.length`. -/
def extractResidualSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (F₀, alive, r) args => ⨆ (f0Addr : ℕ) (aliveAddr : ℕ) (h : ℕ),
    ⌜args = [f0Addr, aliveAddr, h] ∧
      F₀.IsValid ∧
      alive.length = F₀.n ∧
      (∀ v < F₀.n, alive.getD v 0 = 0 ∨ alive.getD v 0 = 1) ∧
      f0Addr + F₀.encode.length < 2 ^ w ∧
      aliveAddr + F₀.n < 2 ^ w ∧
      h + (2 + 2 * F₀.m) + r < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list f0Addr F₀.encode *
    Assn.list aliveAddr alive *
    Assn.free h (2 + 2 * F₀.m + r) *
    $ ((100 * F₀.m + 60 : ℕ) : ℤ)
  post := fun (F₀, alive, r) args ret => ⨆ (f0Addr : ℕ) (aliveAddr : ℕ) (h : ℕ),
    let F_res := residualGraph F₀ (aliveFinset alive F₀.n)
    ⌜args = [f0Addr, aliveAddr, h] ∧
      ret = F_res.encode.length ∧
      F_res.encode.length ≤ 2 + 2 * F₀.m⌝ *
    Assn.list f0Addr F₀.encode *
    Assn.list aliveAddr alive *
    Assn.list h F_res.encode *
    Assn.block (h + F_res.encode.length) (2 + 2 * F₀.m - F_res.encode.length) *
    Assn.free (h + (2 + 2 * F₀.m)) r

end

private lemma graph_encode_split (G : Graph) (a : ℕ) :
    Assn.list a G.encode = (a ↦ G.n) * (a + 1 ↦ G.m) * Assn.list (a + 2) (edgeCells G.edges) := by
  have henc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, encPairs, edgeCells, Graph.m]
  rw [henc, Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]
  simp only [List.length_cons, List.length_nil]

public theorem extractResidual_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some extractResidual) :
    Meets w P f (extractResidualSpec w) := by
  sep_enter ⟨F₀, alive, r⟩ with hVal hlen hbin hf0F halF hhF hw1
  wr_set V_F := aliveFinset alive F₀.n
  have hf0_len : F₀.encode.length = 2 + 2 * F₀.m := graph_encode_length F₀
  sep_apply graph_encode_split F₀ f0Addr
  have hfree_split : Assn.free h (2 + 2 * F₀.m + r) =
      (h ↦ 0) * (h + 1 ↦ 0) *
      Assn.list (h + 2) (edgeCells ((F₀.edges.take 0).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)) ++
        List.replicate (2 * F₀.m - 2 * ((F₀.edges.take 0).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)).length) 0) *
      Assn.free (h + (2 + 2 * F₀.m)) r := by
    have h1 := Assn.free_add' h 1 (1 + (2 * F₀.m + r))
    have h2 := Assn.free_add' (h + 1) 1 (2 * F₀.m + r)
    have h3 := Assn.free_add' (h + 1 + 1) (2 * F₀.m) r
    rw [show 2 + 2 * F₀.m + r = 1 + (1 + (2 * F₀.m + r)) by wr_omega, h1, h2, h3]
    simp only [Assn.free, List.take_zero, List.filter_nil, edgeCells, List.flatMap_nil,
      List.nil_append, List.length_nil, Nat.mul_zero, Nat.sub_zero, List.replicate_one,
      Assn.list_singleton]
    rw [show h + 1 + 1 = h + 2 by wr_omega, show h + 2 + 2 * F₀.m = h + (2 + 2 * F₀.m) by wr_omega]
    ac_rfl
  sep_apply hfree_split
  sep_step; sep_step; sep_step; sep_step; sep_step
  have htot_ec : (edgeCells F₀.edges).length = 2 * F₀.m := by
    rw [length_edgeCells]; simp [Graph.m]; wr_omega
  sep_for (fun j (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let kept := (F₀.edges.take j).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)
    (⟨[f0Addr, aliveAddr, h, F₀.n, F₀.m, h + 2, kept.length, j,
       tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2],
      j ≤ F₀.m,
      80 * (F₀.m - j) + 30,
      [f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
       Assn.list aliveAddr alive, h ↦ F₀.n, h + 1 ↦ 0,
       Assn.list (h + 2) (edgeCells kept ++ List.replicate (2 * F₀.m - 2 * kept.length) 0),
       Assn.free (h + (2 + 2 * F₀.m)) r]⟩ : SInv))
    with ⟨uv, vv, auv, avv, okv⟩
  · wr_set kept := (F₀.edges.take j).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)
    have hj_lt : j < F₀.edges.length := hhi
    wr_set ej := F₀.edges[j]'hj_lt
    have hej_val := hVal ej (List.getElem_mem hj_lt)
    have hkept_le : kept.length ≤ j := (List.length_filter_le _ _).trans (by simp)
    have hbuflen : (edgeCells kept ++ List.replicate (2 * F₀.m - 2 * kept.length) 0).length = 2 * F₀.m := by
      rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
    have hu_ec : (edgeCells F₀.edges)[j + j]'(by rw [htot_ec]; wr_omega) = ej.1 :=
      edgeCells_getElem_even F₀.edges hj_lt
    have hv_ec : (edgeCells F₀.edges)[j + j + 1]'(by rw [htot_ec]; wr_omega) = ej.2 :=
      edgeCells_getElem_odd F₀.edges hj_lt
    sep_step; sep_step
    have hu_eq : u = ej.1 := by rw [hu, hu_ec]
    have hv_eq : v = ej.2 := by rw [hv, hv_ec]
    subst hu_eq; subst hv_eq
    have hu_al : ej.1 < alive.length := by rw [hlen]; exact hej_val.1
    have hv_al : ej.2 < alive.length := by rw [hlen]; exact hej_val.2
    sep_step; sep_step
    have hau_get : au = alive.getD ej.1 0 := by rw [hau, ← List.getD_eq_getElem _ 0 hu_al]
    have hav_get : av = alive.getD ej.2 0 := by rw [hav, ← List.getD_eq_getElem _ 0 hv_al]
    have hprod_lt : au * av < 2 ^ w := by
      rcases hbin ej.1 hej_val.1 with h1 | h1 <;> rcases hbin ej.2 hej_val.2 with h2 | h2 <;>
        rw [hau_get, hav_get, h1, h2] <;> wr_omega
    sep_step
    have htake : F₀.edges.take (j + 1) = F₀.edges.take j ++ [ej] :=
      List.take_succ_eq_append_getElem hj_lt
    sep_step
    · -- `ok ≠ 0`
      have hmem : ej.1 ∈ V_F ∧ ej.2 ∈ V_F :=
        (alive_prod_ne_zero hlen hbin hej_val.1 hej_val.2).mp (by rw [← hau_get, ← hav_get]; exact hcond)
      have hkept' : (F₀.edges.take (j + 1)).filter (fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)) =
          kept ++ [ej] := by
        rw [htake, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true hmem]; rfl
      have hlen' : ((F₀.edges.take (j + 1)).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)).length =
          kept.length + 1 := by rw [hkept', List.length_append, List.length_singleton]
      have hbuf_upd :
          ((edgeCells kept ++ List.replicate (2 * F₀.m - 2 * kept.length) 0).set (kept.length + kept.length) ej.1).set
            (kept.length + kept.length + 1) ej.2 =
          edgeCells ((F₀.edges.take (j + 1)).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)) ++
            List.replicate (2 * F₀.m - 2 * ((F₀.edges.take (j + 1)).filter fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)).length) 0 := by
        have hlen_ec : (edgeCells kept).length = kept.length + kept.length := length_edgeCells kept
        rw [← hlen_ec, list_set_pad_two (edgeCells kept) (2 * F₀.m - 2 * kept.length) ej.1 ej.2 (by wr_omega),
            hkept', edgeCells_append, edgeCells_singleton, List.length_append, List.length_singleton]
        congr 2
      sep_step; sep_step; sep_step; sep_step; sep_step
      rw [hbuf_upd]
      sep_step
    · -- `ok = 0`
      have hnot : ¬ (ej.1 ∈ V_F ∧ ej.2 ∈ V_F) := fun hm =>
        ((alive_prod_ne_zero hlen hbin hej_val.1 hej_val.2).mpr hm) (by rw [← hau_get, ← hav_get]; exact hcond)
      have hkept' : (F₀.edges.take (j + 1)).filter (fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)) = kept := by
        rw [htake, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_false hnot]
        simp [kept]
      sep_step
      rw [← hkept']
      sep_step
  · -- Loop exit (`j = F₀.m`)
    have hkept_fin : (F₀.edges.take F₀.m).filter (fun e => decide (e.1 ∈ V_F ∧ e.2 ∈ V_F)) =
        (residualGraph F₀ V_F).edges := by
      simp [residualGraph, TreeDecomp.edgesIn, Graph.m]
    rw [hkept_fin]
    wr_set F_res := residualGraph F₀ V_F
    have hmres_le : F_res.m ≤ F₀.m := by
      change (TreeDecomp.edgesIn F₀ V_F).length ≤ F₀.edges.length
      exact List.length_filter_le _ _
    have hmres_eq : F_res.edges.length = F_res.m := rfl
    have hF_res_len : F_res.encode.length = 2 + 2 * F_res.m := graph_encode_length F_res
    sep_step
    sep_apply Assn.list_append (h + 2) (edgeCells F_res.edges) (List.replicate (2 * F₀.m - 2 * F_res.edges.length) 0)
    have hblk_tail : Assn.list (h + 2 + (edgeCells F_res.edges).length)
        (List.replicate (2 * F₀.m - 2 * F_res.edges.length) 0) ≤
        Assn.block (h + F_res.encode.length) (2 + 2 * F₀.m - F_res.encode.length) := by
      rw [length_edgeCells, hmres_eq, show h + 2 + (F_res.m + F_res.m) = h + F_res.encode.length by wr_omega,
          show 2 * F₀.m - 2 * F_res.m = 2 + 2 * F₀.m - F_res.encode.length by wr_omega]
      exact Assn.list_le_block List.length_replicate
    sep_apply hblk_tail
    have hres_enc : (h ↦ F₀.n) * (h + 1 ↦ F_res.m) * Assn.list (h + 2) (edgeCells F_res.edges) =
        Assn.list h F_res.encode := (graph_encode_split F_res h).symm
    have hF_res_len' : (residualGraph F₀ (aliveFinset alive F₀.n)).encode.length = 2 + 2 * F_res.m := hF_res_len
    sep_apply hres_enc
    sep_apply (graph_encode_split F₀ f0Addr).symm
    sep_run

/-! ## Procedure 2: `extendTreeDecomp` -/

@[expose] public section

/-- Scratch space (in words) for `extendTreeDecomp`: 4-word output header plus 3 buffers of size
`encLen` (`boAddr`, `beAddr`, `teAddr`). -/
def extendTDSpace (encLen : ℕ) : ℕ :=
  4 + 3 * encLen

/-- Decode `D.encode` at `encAddr` (length `encLen`) and build the flat `BagQuery` layout
`(bagOffsets D', D'.bags.flatten, edgeCells D'.treeEdges)` for `D' = D.addVertexAll newV`,
writing `[D'.k, boAddr, beAddr, teAddr]` at `h .. h + 3` and returning `h + extendTDSpace encLen`. -/
wram_def extendTreeDecomp (encAddr, encLen, newV, h) {
  kBags := mem[encAddr]
  boAddr := h + 4
  beAddr := boAddr + encLen
  teAddr := beAddr + encLen
  pos := 1
  off := 0
  for t in 0 .. kBags {
    mem[boAddr + t] := off
    mem[beAddr + off] := newV
    off := off + 1
    blen := mem[encAddr + pos]
    pos := pos + 1
    for i in 0 .. blen {
      x := mem[encAddr + pos]
      mem[beAddr + off] := x
      pos := pos + 1
      off := off + 1
    }
    skip
  }
  mem[boAddr + kBags] := off
  mT := mem[encAddr + pos]
  pos := pos + 1
  mT2 := mT + mT
  for j in 0 .. mT2 {
    x := mem[encAddr + pos]
    mem[teAddr + j] := x
    pos := pos + 1
  }
  mem[h] := kBags
  mem[h + 1] := boAddr
  mem[h + 2] := beAddr
  mem[h + 3] := teAddr
  return teAddr + encLen
}

/-- Specification of `extendTreeDecomp`: decodes `D.encode` into the flat `BagQuery` layout of
`D' = D.addVertexAll newV` in `extendTDSpace D.encode.length` words of space and
`120 * D.encode.length + 120` steps. -/
def extendTreeDecompSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ) where
  pre := fun (D, newV, r) args => ⨆ (encAddr : ℕ) (h : ℕ),
    ⌜args = [encAddr, D.encode.length, newV, h] ∧
      encAddr + D.encode.length < 2 ^ w ∧
      newV < 2 ^ w ∧
      h + extendTDSpace D.encode.length + r < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list encAddr D.encode *
    Assn.free h (extendTDSpace D.encode.length + r) *
    $ ((120 * D.encode.length + 120 : ℕ) : ℤ)
  post := fun (D, newV, r) args ret => ⨆ (encAddr : ℕ) (h : ℕ),
    let D' := D.addVertexAll newV
    let L := D.encode.length
    let boAddr := h + 4
    let beAddr := boAddr + L
    let teAddr := beAddr + L
    ⌜args = [encAddr, L, newV, h] ∧
      ret = h + extendTDSpace L ∧
      D'.k + 1 ≤ L ∧ bagTotalSize D' ≤ L ∧ 2 * D'.treeEdges.length ≤ L⌝ *
    Assn.list encAddr D.encode *
    (h ↦ D'.k) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
    Assn.list boAddr (bagOffsets D') *
    Assn.block (boAddr + (D'.k + 1)) (L - (D'.k + 1)) *
    Assn.list beAddr D'.bags.flatten *
    Assn.block (beAddr + bagTotalSize D') (L - bagTotalSize D') *
    Assn.list teAddr (edgeCells D'.treeEdges) *
    Assn.block (teAddr + 2 * D'.treeEdges.length) (L - 2 * D'.treeEdges.length) *
    Assn.free (h + extendTDSpace L) r

end

private lemma encLists_length (ls : List (List ℕ)) :
    (encLists ls).length = 1 + ls.length + (ls.map List.length).sum := by
  unfold encLists encList
  simp only [List.length_cons, List.length_flatMap]
  induction ls with
  | nil => simp
  | cons x tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

private lemma treeDecomp_encode_length (D : TreeDecomp) :
    D.encode.length = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := by
  unfold TreeDecomp.encode TreeDecomp.k bagTotalSize
  rw [List.length_append, encLists_length, encPairs_length]
  wr_omega

private lemma flatMap_encList_take_succ (ls : List (List ℕ)) {t : ℕ} (ht : t < ls.length) :
    (ls.take (t + 1)).flatMap encList =
      (ls.take t).flatMap encList ++ ((ls[t]'ht).length :: ls[t]'ht) := by
  rw [List.take_succ_eq_append_getElem ht, List.flatMap_append, List.flatMap_singleton]
  rfl

private lemma flatMap_encList_length (ls : List (List ℕ)) :
    (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
  have := encLists_length ls
  unfold encLists at this
  simp only [List.length_cons] at this
  wr_omega

private lemma encode_get_bag_len (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    let pos := 1 + ((D.bags.take t).flatMap encList).length
    D.encode[pos]'(by
      dsimp only [pos]
      have ht_le : t ≤ D.bags.length := by change t < D.bags.length at ht; wr_omega
      rw [treeDecomp_encode_length, flatMap_encList_length, List.length_take_of_le ht_le]
      have hsub : ((D.bags.take t).map List.length).sum ≤ bagTotalSize D := by
        have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
        simp only [List.map_append, List.sum_append] at hsp
        unfold bagTotalSize; wr_omega
      wr_omega) = (D.bags[t]'ht).length := by
  intro pos
  have ht' : t < D.bags.length := ht
  have hsplit : D.bags = D.bags.take t ++ D.bags[t]'ht' :: D.bags.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht', List.take_append_drop]
  have henc : D.encode =
      (D.k :: (D.bags.take t).flatMap encList) ++
      ((D.bags[t]'ht').length :: D.bags[t]'ht') ++
      (D.bags.drop (t + 1)).flatMap encList ++ encPairs D.treeEdges := by
    have heq1 : D.bags.flatMap encList =
        (D.bags.take t).flatMap encList ++ ((D.bags[t]'ht').length :: D.bags[t]'ht') ++
        (D.bags.drop (t + 1)).flatMap encList := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]; simp [encList, List.append_assoc]
    unfold TreeDecomp.encode encLists
    rw [heq1]; simp [TreeDecomp.k, List.append_assoc]
  have hlen1 : (D.k :: (D.bags.take t).flatMap encList).length = pos := by
    simp [pos]; wr_omega
  simp only [henc]
  have hlt1 : pos < ((D.k :: (D.bags.take t).flatMap encList) ++ ((D.bags[t]'ht').length :: D.bags[t]'ht')).length := by
    rw [List.length_append, hlen1, List.length_cons]; wr_omega
  have hlt2 : pos < (((D.k :: (D.bags.take t).flatMap encList) ++ ((D.bags[t]'ht').length :: D.bags[t]'ht')) ++
      (D.bags.drop (t + 1)).flatMap encList).length := by
    rw [List.length_append]; wr_omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
      List.getElem_append_right (by wr_omega)]
  simp [hlen1]; rfl

private lemma encode_get_bag_elem (D : TreeDecomp) {t i : ℕ} (ht : t < D.k)
    (hi : i < (D.bags[t]'ht).length) :
    let pos := 1 + ((D.bags.take t).flatMap encList).length + 1 + i
    D.encode[pos]'(by
      dsimp only [pos]
      have ht_le : t ≤ D.bags.length := by change t < D.bags.length at ht; wr_omega
      rw [treeDecomp_encode_length, flatMap_encList_length, List.length_take_of_le ht_le]
      have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
      rw [List.drop_eq_getElem_cons ht] at hsp
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsp
      unfold bagTotalSize; wr_omega) = (D.bags[t]'ht)[i]'hi := by
  intro pos
  have ht' : t < D.bags.length := ht
  have hsplit : D.bags = D.bags.take t ++ D.bags[t]'ht' :: D.bags.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht', List.take_append_drop]
  have henc : D.encode =
      (D.k :: (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length]) ++
      (D.bags[t]'ht') ++
      (D.bags.drop (t + 1)).flatMap encList ++ encPairs D.treeEdges := by
    have heq1 : D.bags.flatMap encList =
        (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length] ++
        (D.bags[t]'ht') ++ (D.bags.drop (t + 1)).flatMap encList := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]; simp [encList, List.append_assoc]
    unfold TreeDecomp.encode encLists
    rw [heq1]; simp [TreeDecomp.k, List.append_assoc]
  have hlen1 : (D.k :: (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length]).length =
      1 + ((D.bags.take t).flatMap encList).length + 1 := by
    simp; wr_omega
  simp only [henc]
  have hlt1 : pos < ((D.k :: (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length]) ++ (D.bags[t]'ht')).length := by
    rw [List.length_append, hlen1]; wr_omega
  have hlt2 : pos < (((D.k :: (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length]) ++ (D.bags[t]'ht')) ++
      (D.bags.drop (t + 1)).flatMap encList).length := by
    rw [List.length_append]; wr_omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
      List.getElem_append_right (by wr_omega)]
  have hsub : pos - (D.k :: (D.bags.take t).flatMap encList ++ [(D.bags[t]'ht').length]).length = i := by
    rw [hlen1]; dsimp only [pos]; wr_omega
  simp only [hsub]; rfl

private lemma encode_get_treeEdges_len (D : TreeDecomp) :
    let pos := (encLists D.bags).length
    D.encode[pos]'(by
      unfold TreeDecomp.encode; rw [List.length_append, encPairs_length]; wr_omega) =
      D.treeEdges.length := by
  intro pos
  unfold TreeDecomp.encode encPairs
  rw [List.getElem_append_right le_rfl]
  simp

private lemma encode_get_treeEdges_cell (D : TreeDecomp) {j : ℕ}
    (hj : j < 2 * D.treeEdges.length) :
    let pos := (encLists D.bags).length + 1 + j
    D.encode[pos]'(by
      unfold TreeDecomp.encode; rw [List.length_append, encPairs_length]; wr_omega) =
      (edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega) := by
  intro pos
  have henc : D.encode = (encLists D.bags ++ [D.treeEdges.length]) ++ edgeCells D.treeEdges := by
    simp [TreeDecomp.encode, encPairs, edgeCells, List.append_assoc]
  have hlen1 : (encLists D.bags ++ [D.treeEdges.length]).length = (encLists D.bags).length + 1 := by
    simp
  simp only [henc]
  rw [List.getElem_append_right (by wr_omega)]
  have hsub : pos - (encLists D.bags ++ [D.treeEdges.length]).length = j := by
    rw [hlen1]; dsimp only [pos]; wr_omega
  simp only [hsub]

private lemma bagOffsets_take_succ (D' : TreeDecomp) {t : ℕ} (ht : t < D'.k) :
    (bagOffsets D').take (t + 1) =
      (bagOffsets D').take t ++ [((D'.bags.take t).map List.length).sum] := by
  have hlen : (bagOffsets D').length = D'.k + 1 := length_bagOffsets D'
  rw [List.take_succ_eq_append_getElem (by wr_omega), bagOffsets_getElem D' (by wr_omega)]

private lemma addVertexAll_bags_take_sum (D : TreeDecomp) (newV t : ℕ) (ht : t ≤ D.k) :
    (((D.addVertexAll newV).bags.take t).map List.length).sum =
      t + ((D.bags.take t).map List.length).sum := by
  simp only [TreeDecomp.addVertexAll, ← List.map_take, List.map_map, Function.comp_def, List.length_cons]
  have hlen : (D.bags.take t).length = t := List.length_take_of_le ht
  clear ht
  generalize D.bags.take t = bs at hlen ⊢
  induction bs generalizing t with
  | nil => simp at hlen; subst hlen; simp
  | cons b bs ih =>
    simp only [List.length_cons] at hlen
    have := ih bs.length rfl
    simp only [List.map_cons, List.sum_cons]
    wr_omega

set_option maxHeartbeats 800000 in
public theorem extendTreeDecomp_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some extendTreeDecomp) :
    Meets w P f (extendTreeDecompSpec w) := by
  sep_enter ⟨D, newV, r⟩ with hencF hnewF hhF hw1
  wr_set D' := D.addVertexAll newV
  wr_set L := D.encode.length
  have hL_eq : L = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := treeDecomp_encode_length D
  have hD'_k : D'.k = D.k := by simp [D', TreeDecomp.addVertexAll, TreeDecomp.k]
  have hD'_te : D'.treeEdges = D.treeEdges := rfl
  have hD'_bt : bagTotalSize D' = D.k + bagTotalSize D := by
    have h1 := addVertexAll_bags_take_sum D newV D.k le_rfl
    have ht1 : (D.addVertexAll newV).bags.take D.k = (D.addVertexAll newV).bags :=
      List.take_of_length_le (by simp [TreeDecomp.addVertexAll, TreeDecomp.k])
    have ht2 : D.bags.take D.k = D.bags := List.take_of_length_le (by simp [TreeDecomp.k])
    rw [ht1, ht2] at h1
    exact h1
  have hbo_le : D'.k + 1 ≤ L := by wr_omega
  have hbe_le : bagTotalSize D' ≤ L := by wr_omega
  have hte_le : 2 * D'.treeEdges.length ≤ L := by rw [hD'_te]; wr_omega
  have hsp_split : Assn.free h (extendTDSpace L + r) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) *
      Assn.list (h + 4) ((bagOffsets D').take 0 ++ List.replicate (L - 0) 0) *
      Assn.list (h + 4 + L) ((D'.bags.take 0).flatten ++ List.replicate (L - 0) 0) *
      Assn.list (h + 4 + L + L) ((edgeCells D'.treeEdges).take 0 ++ List.replicate (L - 0) 0) *
      Assn.free (h + extendTDSpace L) r := by
    have h1 := Assn.free_add' h 1 (1 + (1 + (1 + (L + (L + (L + r))))))
    have h2 := Assn.free_add' (h + 1) 1 (1 + (1 + (L + (L + (L + r)))))
    have h3 := Assn.free_add' (h + 1 + 1) 1 (1 + (L + (L + (L + r))))
    have h4 := Assn.free_add' (h + 1 + 1 + 1) 1 (L + (L + (L + r)))
    have h5 := Assn.free_add' (h + 1 + 1 + 1 + 1) L (L + (L + r))
    have h6 := Assn.free_add' (h + 1 + 1 + 1 + 1 + L) L (L + r)
    have h7 := Assn.free_add' (h + 1 + 1 + 1 + 1 + L + L) L r
    rw [show extendTDSpace L + r = 1 + (1 + (1 + (1 + (L + (L + (L + r)))))) by unfold extendTDSpace; wr_omega,
        h1, h2, h3, h4, h5, h6, h7]
    simp only [Assn.free, List.take_zero, List.flatten_nil, List.nil_append, Nat.sub_zero,
      List.replicate_one, Assn.list_singleton]
    rw [show h + 1 + 1 = h + 2 by wr_omega, show h + 2 + 1 = h + 3 by wr_omega,
        show h + 3 + 1 = h + 4 by wr_omega, show h + 4 + L + L + L = h + extendTDSpace L by unfold extendTDSpace; wr_omega]
    ac_rfl
  sep_apply hsp_split
  have henc0 : D.encode[0]'(by wr_omega) = D.k := by
    simp [TreeDecomp.encode, encLists, TreeDecomp.k]
  sep_step
  have hkBags_eq : kBags = D.k := by rw [hkBags, henc0]
  subst hkBags_eq
  -- unfold space bound so pointer arithmetic fits in a word
  have hhF' : h + 4 + L + L + L + r < 2 ^ w := by unfold extendTDSpace at hhF; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  try subst beAddr
  -- Outer `for t in 0 .. D.k`
  sep_for (fun t (tmp : ℕ × ℕ × ℕ) =>
    let pos_t := 1 + ((D.bags.take t).flatMap encList).length
    let off_t := ((D'.bags.take t).map List.length).sum
    (⟨[encAddr, L, newV, h, D.k, h + 4, h + 4 + L, h + 4 + L + L, pos_t, off_t, t,
       tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0],
      t ≤ D.k,
      90 * (L - pos_t) + 50,
      [Assn.list encAddr D.encode,
       h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0,
       Assn.list (h + 4) ((bagOffsets D').take t ++ List.replicate (L - t) 0),
       Assn.list (h + 4 + L) ((D'.bags.take t).flatten ++ List.replicate (L - off_t) 0),
       Assn.list (h + 4 + L + L) ((edgeCells D'.treeEdges).take 0 ++ List.replicate (L - 0) 0),
       Assn.free (h + extendTDSpace L) r]⟩ : SInv))
    with ⟨blenv, iv, xv⟩
  · wr_set pos_t := 1 + ((D.bags.take t).flatMap encList).length
    wr_set off_t := ((D'.bags.take t).map List.length).sum
    wr_set bag_t := D.bags[t]'hhi
    have ht_bags : t ≤ D.bags.length := by change t < D.bags.length at hhi; wr_omega
    have hpos_t_eq : pos_t = 1 + t + ((D.bags.take t).map List.length).sum := by
      dsimp only [pos_t]; rw [flatMap_encList_length, List.length_take_of_le ht_bags]; wr_omega
    have hoff_t_eq : off_t = t + ((D.bags.take t).map List.length).sum :=
      addVertexAll_bags_take_sum D newV t (by wr_omega)
    have hsp_sum := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
    rw [List.drop_eq_getElem_cons hhi] at hsp_sum
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsp_sum
    have hbag_le : ((D.bags.take t).map List.length).sum + bag_t.length ≤ bagTotalSize D := by
      change ((D.bags.take t).map List.length).sum + (D.bags[t]'hhi).length ≤ (D.bags.map List.length).sum
      wr_omega
    have hpos_le : pos_t + 1 + bag_t.length ≤ L := by wr_omega
    have hoff_le : off_t + 1 + bag_t.length ≤ L := by wr_omega
    have hbo_take_len : ((bagOffsets D').take t).length = t := by
      rw [List.length_take_of_le (by rw [length_bagOffsets, hD'_k]; wr_omega)]
    have hbe_take_len : ((D'.bags.take t).flatten).length = off_t := by
      simp [off_t, List.length_flatten]
    -- `mem[boAddr + t] := off; mem[beAddr + off] := newV; off := off + 1`
    sep_step
    rw [list_set_pad_one_at hbo_take_len (by wr_omega),
        ← bagOffsets_take_succ D' (by rw [hD'_k]; exact hhi)]
    sep_step
    rw [list_set_pad_one_at hbe_take_len (by wr_omega)]
    sep_step
    -- `blen := mem[encAddr + pos]; pos := pos + 1`
    sep_step
    have hblen_eq : blen = bag_t.length := by rw [hblen]; exact encode_get_bag_len D hhi
    subst hblen_eq
    sep_step
    -- Inner `for i in 0 .. bag_t.length`
    have hbuf0 : ((D'.bags.take t).flatten ++ [newV]) ++ List.replicate (L - off_t - 1) 0 =
        ((D'.bags.take t).flatten ++ newV :: bag_t.take 0) ++ List.replicate (L - (off_t + 1 + 0)) 0 := by
      simp [Nat.sub_sub]
    rw [hbuf0]
    sep_for (fun i (xv' : ℕ) =>
      (⟨[encAddr, L, newV, h, D.k, h + 4, h + 4 + L, h + 4 + L + L,
         pos_t + 1 + i, off_t + 1 + i, t, bag_t.length, i, xv', 0, 0, 0],
        i ≤ bag_t.length,
        50 * (bag_t.length - i) + 90 * (L - (pos_t + 1 + bag_t.length)) + 60,
        [Assn.list encAddr D.encode,
         h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0,
         Assn.list (h + 4) ((bagOffsets D').take (t + 1) ++ List.replicate (L - (t + 1)) 0),
         Assn.list (h + 4 + L) (((D'.bags.take t).flatten ++ newV :: bag_t.take i) ++
           List.replicate (L - (off_t + 1 + i)) 0),
         Assn.list (h + 4 + L + L) ((edgeCells D'.treeEdges).take 0 ++ List.replicate (L - 0) 0),
         Assn.free (h + extendTDSpace L) r]⟩ : SInv))
      with xv'
    · have hpre_len : ((D'.bags.take t).flatten ++ newV :: bag_t.take i).length = off_t + 1 + i := by
        simp [hbe_take_len, List.length_take_of_le (by wr_omega : i ≤ bag_t.length)]; wr_omega
      sep_step
      have hx_val : x = bag_t[i]'hhi_1 := by rw [hx]; exact encode_get_bag_elem D hhi hhi_1
      subst hx_val
      sep_step
      rw [list_set_pad_one_at hpre_len (by wr_omega)]
      have htake_i : ((D'.bags.take t).flatten ++ newV :: bag_t.take i) ++ [bag_t[i]'hhi_1] =
          (D'.bags.take t).flatten ++ newV :: bag_t.take (i + 1) := by
        rw [List.take_succ_eq_append_getElem hhi_1]; simp [List.append_assoc]
      rw [htake_i, show L - (off_t + 1 + i) - 1 = L - (off_t + 1 + (i + 1)) by wr_omega]
      sep_step; sep_step
    · -- Inner loop exit (`i = bag_t.length`)
      have hhi' : t < D'.bags.length := by change t < D'.k; wr_omega
      have hpos_next : pos_t + 1 + bag_t.length = 1 + ((D.bags.take (t + 1)).flatMap encList).length := by
        rw [flatMap_encList_take_succ D.bags hhi, List.length_append, List.length_cons]
        simp [pos_t, bag_t]; wr_omega
      have hoff_next : off_t + 1 + bag_t.length = ((D'.bags.take (t + 1)).map List.length).sum := by
        rw [List.take_succ_eq_append_getElem hhi',
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hbag' : D'.bags[t]'hhi' = newV :: bag_t := by
          simp only [D', TreeDecomp.addVertexAll, List.getElem_map]; rfl
        rw [hbag', List.length_cons]; wr_omega
      have hflat_next : (D'.bags.take t).flatten ++ newV :: bag_t.take bag_t.length =
          (D'.bags.take (t + 1)).flatten := by
        rw [List.take_length, List.take_succ_eq_append_getElem hhi',
            List.flatten_append, List.flatten_singleton]
        simp only [D', TreeDecomp.addVertexAll, List.getElem_map]; rfl
      rw [hflat_next, hoff_next]
      sep_step
  · -- Outer loop exit (`t = D.k`)
    have hpos_end : 1 + ((D.bags.take D.k).flatMap encList).length = (encLists D.bags).length := by
      rw [List.take_of_length_le (by simp [TreeDecomp.k])]; unfold encLists; simp; wr_omega
    have hoff_end : ((D'.bags.take D.k).map List.length).sum = bagTotalSize D' := by
      rw [List.take_of_length_le (by simp [D', TreeDecomp.addVertexAll, TreeDecomp.k])]; rfl
    have hflat_end : (D'.bags.take D.k).flatten = D'.bags.flatten := by
      rw [List.take_of_length_le (by simp [D', TreeDecomp.addVertexAll, TreeDecomp.k])]
    rw [hpos_end, hoff_end, hflat_end]
    have hbo_take_end : ((bagOffsets D').take D.k).length = D.k := by
      rw [List.length_take_of_le (by rw [length_bagOffsets, hD'_k]; wr_omega)]
    -- `mem[boAddr + kBags] := off`
    sep_step
    rw [list_set_pad_one_at hbo_take_end (by wr_omega)]
    have hbo_full : (bagOffsets D').take D.k ++ [bagTotalSize D'] = bagOffsets D' := by
      have hlen := length_bagOffsets D'
      rw [← hD'_k]
      have h2 := List.take_succ_eq_append_getElem (l := bagOffsets D') (i := D'.k) (by wr_omega)
      rw [bagOffsets_last D'] at h2
      rw [← h2, List.take_of_length_le (by wr_omega)]
    rw [hbo_full]
    -- `mT := mem[encAddr + pos]; pos := pos + 1; mT2 := mT + mT`
    have hL_split : L = (encLists D.bags).length + 1 + 2 * D.treeEdges.length := by
      change D.encode.length = _
      unfold TreeDecomp.encode; rw [List.length_append, encPairs_length]; wr_omega
    have hencLists_lt : (encLists D.bags).length < D.encode.length := by wr_omega
    sep_step
    have hmT_eq : mT = D.treeEdges.length := by rw [hmT]; exact encode_get_treeEdges_len D
    subst hmT_eq
    sep_step; sep_step
    -- `for j in 0 .. mT2`
    have hmT2_eq : mT2 = 2 * D.treeEdges.length := by wr_omega
    subst hmT2_eq
    sep_for (fun j (xv' : ℕ) =>
      (⟨[encAddr, L, newV, h, D.k, h + 4, h + 4 + L, h + 4 + L + L,
         (encLists D.bags).length + 1 + j, bagTotalSize D', D.k, blenv, iv, xv',
         D.treeEdges.length, 2 * D.treeEdges.length, j],
        j ≤ 2 * D.treeEdges.length,
        40 * (2 * D.treeEdges.length - j) + 40,
        [Assn.list encAddr D.encode,
         h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0,
         Assn.list (h + 4) (bagOffsets D' ++ List.replicate (L - D.k - 1) 0),
         Assn.list (h + 4 + L) (D'.bags.flatten ++ List.replicate (L - bagTotalSize D') 0),
         Assn.list (h + 4 + L + L) ((edgeCells D'.treeEdges).take j ++ List.replicate (L - j) 0),
         Assn.free (h + extendTDSpace L) r]⟩ : SInv))
      with xv'
    · have hte_take_len : ((edgeCells D'.treeEdges).take j).length = j :=
        List.length_take_of_le (by rw [length_edgeCells, hD'_te]; wr_omega)
      have hlt_enc : (encLists D.bags).length + 1 + j < D.encode.length := by wr_omega
      sep_step
      have hx_val : x = (edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega) := by
        rw [hx]; exact encode_get_treeEdges_cell D hhi
      have hte_buflen : ((edgeCells D'.treeEdges).take j ++ List.replicate (L - j) 0).length = L := by
        rw [List.length_append, hte_take_len, List.length_replicate]; wr_omega
      sep_step
      rw [hx_val, list_set_pad_one_at hte_take_len (by wr_omega)]
      have htake_j : (edgeCells D'.treeEdges).take j ++ [(edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega)] =
          (edgeCells D'.treeEdges).take (j + 1) := by
        rw [hD'_te, ← List.take_succ_eq_append_getElem (by rw [length_edgeCells]; wr_omega)]
      rw [htake_j, show L - j - 1 = L - (j + 1) by wr_omega]
      sep_step
    · -- Final stores & block releases
      have hte_full : (edgeCells D'.treeEdges).take (2 * D.treeEdges.length) = edgeCells D'.treeEdges := by
        rw [List.take_of_length_le (by rw [length_edgeCells, hD'_te]; wr_omega)]
      rw [hte_full]
      sep_step; sep_step; sep_step; sep_step
      sep_apply Assn.list_append (h + 4) (bagOffsets D') (List.replicate (L - D.k - 1) 0)
      sep_apply Assn.list_append (h + 4 + L) D'.bags.flatten (List.replicate (L - bagTotalSize D') 0)
      sep_apply Assn.list_append (h + 4 + L + L) (edgeCells D'.treeEdges) (List.replicate (L - 2 * D.treeEdges.length) 0)
      have hblk1 : Assn.list (h + 4 + (bagOffsets D').length) (List.replicate (L - D.k - 1) 0) ≤
          Assn.block (h + 4 + (D'.k + 1)) (L - (D'.k + 1)) := by
        rw [length_bagOffsets, show L - D.k - 1 = L - (D'.k + 1) by wr_omega]
        exact Assn.list_le_block List.length_replicate
      have hblk2 : Assn.list (h + 4 + L + D'.bags.flatten.length) (List.replicate (L - bagTotalSize D') 0) ≤
          Assn.block (h + 4 + L + bagTotalSize D') (L - bagTotalSize D') := by
        rw [length_flatten_bags]; exact Assn.list_le_block List.length_replicate
      have hblk3 : Assn.list (h + 4 + L + L + (edgeCells D'.treeEdges).length)
          (List.replicate (L - 2 * D.treeEdges.length) 0) ≤
          Assn.block (h + 4 + L + L + 2 * D'.treeEdges.length) (L - 2 * D'.treeEdges.length) := by
        rw [length_edgeCells, hD'_te,
            show h + 4 + L + L + (D.treeEdges.length + D.treeEdges.length) =
              h + 4 + L + L + 2 * D.treeEdges.length by wr_omega]
        exact Assn.list_le_block List.length_replicate
      sep_apply hblk1; sep_apply hblk2; sep_apply hblk3
      rw [← hD'_k]
      sep_run
      all_goals (unfold extendTDSpace at *; wr_omega)

/-! ## Procedure 3: `buildRimQuery` -/

@[expose] public section

/-- Scratch space (in words) for `buildRimQuery`: 5-word header + edge cells `2 * (m₀ + nJ)` +
vertex labels `(nJ + 2)` + edge labels `(m₀ + nJ)` + surviving original indices `m₀` + temporary
`onOmega` table `nJ`. -/
def buildRimQuerySpace (J : Graph) (Ω : List ℕ) : ℕ :=
  7 + 4 * (rimAugGraph J Ω).m + 5 * J.n

/-- Time budget for `buildRimQuery`. -/
def buildRimQueryCost (J : Graph) (Ω : List ℕ) (F₀_simp : Graph) : ℕ :=
  200 * (J.n + (rimAugGraph J Ω).m + F₀_simp.m + Ω.length + 1) + 300

/-- Build `rimQueryLabelled J Ω V_F` (`eAddr`, `vlAddr`, `elAddr`) and the surviving-edge map
`origAddr` (`rimQueryEdgeOrig`) in one linear pass from `S.encode`, `F₀.encode`, `F₀_simp` CSR,
and `alive`, writing `[mSurv, eAddr, vlAddr, elAddr, origAddr]` at `h .. h + 4` and returning
`h + buildRimQuerySpace J Ω`. -/
wram_def buildRimQuery (sAddr, f0Addr, oS, nbS, aliveAddr, h) {
  nJ := mem[sAddr]
  mJ := mem[sAddr + 1]
  omPos := sAddr + 2 + mJ + mJ
  omLen := mem[omPos]
  m0 := mem[f0Addr + 1]
  mMax := m0 + nJ
  eAddr := h + 5
  vlAddr := eAddr + mMax + mMax
  elAddr := vlAddr + nJ + 2
  origAddr := elAddr + mMax
  onOm := origAddr + m0
  -- 1. Mark `onOm[v] := 1` for `v ∈ Ω`.
  for i in 0 .. omLen {
    v := mem[omPos + 1 + i]
    mem[onOm + v] := 1
  }
  -- 2. Compute vertex labels `vlAddr[0 .. nJ + 1]`.
  for v in 0 .. nJ {
    av := mem[aliveAddr + v]
    if av {
      lo := mem[oS + v]
      hi := mem[oS + v + 1]
      hi := hi - lo
      intact := 1
      for idx in 0 .. hi {
        u := mem[nbS + lo + idx]
        au := mem[aliveAddr + u]
        if au {
          skip
        } else {
          intact := 0
        }
        skip
      }
      isOm := mem[onOm + v]
      mem[vlAddr + v] := 1 + intact + intact + isOm
    } else {
      mem[vlAddr + v] := 0
    }
    skip
  }
  aHub := mem[aliveAddr + nJ]
  mem[vlAddr + nJ] := 5 * aHub
  mem[vlAddr + nJ + 1] := 6
  -- 3. Collect surviving edges, edge labels, and `origAddr`.
  mSurv := 0
  mJOm := mJ + omLen
  for j in 0 .. m0 {
    u := mem[f0Addr + 2 + j + j]
    v := mem[f0Addr + 2 + j + j + 1]
    au := mem[aliveAddr + u]
    av := mem[aliveAddr + v]
    ok := au * av
    if ok {
      mem[eAddr + mSurv + mSurv] := u
      mem[eAddr + mSurv + mSurv + 1] := v
      mem[origAddr + mSurv] := j
      if j < mJ {
        mem[elAddr + mSurv] := 0
      } else {
        if j < mJOm {
          mem[elAddr + mSurv] := 1
        } else {
          mem[elAddr + mSurv] := 2
        }
      }
      mSurv := mSurv + 1
    }
    skip
  }
  -- 4. Append fresh-hub spokes `(nJ + 1, v)` with label `3`.
  for v in 0 .. nJ {
    k := mSurv + v
    mem[eAddr + k + k] := nJ + 1
    mem[eAddr + k + k + 1] := v
    mem[elAddr + k] := 3
  }
  mem[h] := mSurv
  mem[h + 1] := eAddr
  mem[h + 2] := vlAddr
  mem[h + 3] := elAddr
  mem[h + 4] := origAddr
  return onOm + nJ
}

/-- Named argument bundle for `buildRimQuery`. -/
structure BuildQueryArg where
  S : Society
  F₀_simp : Graph
  alive : List ℕ
  r : ℕ

/-- Specification of `buildRimQuery`: constructs the flat arrays of `rimQueryLabelled S.graph S.sites V_F`
and `origList = (survivingRimEdges S.graph S.sites V_F).map Fin.val` at `[h, h + buildRimQuerySpace)`. -/
noncomputable def buildRimQuerySpec (w : ℕ) : Spec BuildQueryArg where
  pre := fun a args => ⨆ (sAddr : ℕ) (f0Addr : ℕ) (oS : ℕ) (nbS : ℕ) (aliveAddr : ℕ) (h : ℕ),
    let J := a.S.graph
    let Ω := a.S.sites
    let F₀ := rimAugGraph J Ω
    ⌜args = [sAddr, f0Addr, oS, nbS, aliveAddr, h] ∧
      a.S.IsValid ∧
      a.F₀_simp.IsSimple ∧
      a.F₀_simp.n = F₀.n ∧
      a.F₀_simp.adj = F₀.adj ∧
      a.alive.length = F₀.n ∧
      (∀ v < F₀.n, a.alive.getD v 0 = 0 ∨ a.alive.getD v 0 = 1) ∧
      sAddr + a.S.encode.length < 2 ^ w ∧
      f0Addr + F₀.encode.length < 2 ^ w ∧
      oS + F₀.n + 1 < 2 ^ w ∧
      nbS + 2 * a.F₀_simp.m < 2 ^ w ∧
      aliveAddr + F₀.n < 2 ^ w ∧
      h + buildRimQuerySpace J Ω + a.r < 2 ^ w ∧
      2 * a.F₀_simp.m + 1 < 2 ^ w ∧
      6 < 2 ^ w⌝ *
    Assn.list sAddr a.S.encode *
    Assn.list f0Addr F₀.encode *
    Assn.adj oS nbS F₀.n (incNbrList a.F₀_simp) *
    Assn.list aliveAddr a.alive *
    Assn.free h (buildRimQuerySpace J Ω + a.r) *
    $ (buildRimQueryCost J Ω a.F₀_simp : ℤ)
  post := fun a args ret => ⨆ (sAddr : ℕ) (f0Addr : ℕ) (oS : ℕ) (nbS : ℕ) (aliveAddr : ℕ) (h : ℕ),
    let J := a.S.graph
    let Ω := a.S.sites
    let F₀ := rimAugGraph J Ω
    let V_F := aliveFinset a.alive F₀.n
    let L := rimQueryLabelled J Ω V_F
    let surv := survivingRimEdges J Ω V_F
    let mMax := F₀.m + J.n
    let eAddr := h + 5
    let vlAddr := eAddr + mMax + mMax
    let elAddr := vlAddr + J.n + 2
    let origAddr := elAddr + mMax
    ⌜args = [sAddr, f0Addr, oS, nbS, aliveAddr, h] ∧
      ret = h + buildRimQuerySpace J Ω ∧
      surv.length ≤ F₀.m ∧ L.graph.m = surv.length + J.n⌝ *
    Assn.list sAddr a.S.encode *
    Assn.list f0Addr F₀.encode *
    Assn.adj oS nbS F₀.n (incNbrList a.F₀_simp) *
    Assn.list aliveAddr a.alive *
    (h ↦ surv.length) * (h + 1 ↦ eAddr) * (h + 2 ↦ vlAddr) * (h + 3 ↦ elAddr) * (h + 4 ↦ origAddr) *
    Assn.list eAddr (edgeCells L.graph.edges) *
    Assn.block (eAddr + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) *
    Assn.list vlAddr L.vLabel *
    Assn.list elAddr L.eLabel *
    Assn.block (elAddr + L.graph.m) (mMax - L.graph.m) *
    Assn.list origAddr (surv.map Fin.val) *
    Assn.block (origAddr + surv.length) (F₀.m - surv.length) *
    Assn.block (origAddr + F₀.m) J.n *
    Assn.free (h + buildRimQuerySpace J Ω) a.r

end

private lemma society_encode_split (S : Society) (a : ℕ) :
    Assn.list a S.encode =
      (a ↦ S.graph.n) * (a + 1 ↦ S.graph.m) * Assn.list (a + 2) (edgeCells S.graph.edges) *
      (a + 2 + (S.graph.m + S.graph.m) ↦ S.sites.length) *
      Assn.list (a + 2 + (S.graph.m + S.graph.m) + 1) S.sites := by
  have henc : S.encode = [S.graph.n, S.graph.m] ++ edgeCells S.graph.edges ++ [S.sites.length] ++ S.sites := by
    simp [Society.encode, Graph.encode, encPairs, encList, edgeCells, Graph.m, List.append_assoc]
  rw [henc]
  simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
    List.length_cons, List.length_nil, length_edgeCells, mul_one]
  rw [show a + (0 + 1) = a + 1 by wr_omega, show a + (0 + 1 + 1) = a + 2 by wr_omega,
      show a + (0 + 1 + 1 + (S.graph.edges.length + S.graph.edges.length)) = a + 2 + (S.graph.m + S.graph.m) by
        simp [Graph.m]; wr_omega,
      show a + (0 + 1 + 1 + (S.graph.edges.length + S.graph.edges.length) + (0 + 1)) =
        a + 2 + (S.graph.m + S.graph.m) + 1 by simp [Graph.m]; wr_omega]

private def omFlagList (nJ : ℕ) (Ω : List ℕ) (i : ℕ) : List ℕ :=
  (List.range nJ).map fun v => if v ∈ Ω.take i then 1 else 0

private lemma omFlagList_zero (nJ : ℕ) (Ω : List ℕ) :
    omFlagList nJ Ω 0 = List.replicate nJ 0 := by
  apply List.ext_getElem (by simp [omFlagList])
  intro k hk _; simp [omFlagList]

private lemma omFlagList_length (nJ : ℕ) (Ω : List ℕ) (i : ℕ) :
    (omFlagList nJ Ω i).length = nJ := by
  simp [omFlagList]

private lemma omFlagList_set (nJ : ℕ) (Ω : List ℕ) {i : ℕ} (hi : i < Ω.length)
    (_hv : Ω[i]'hi < nJ) :
    (omFlagList nJ Ω i).set (Ω[i]'hi) 1 = omFlagList nJ Ω (i + 1) := by
  apply List.ext_getElem (by simp [omFlagList])
  intro k hk _
  simp only [List.length_set, omFlagList_length] at hk
  rw [List.getElem_set]
  simp only [omFlagList, List.getElem_map, List.getElem_range, List.take_succ_eq_append_getElem hi,
    List.mem_append, List.mem_singleton]
  by_cases h1 : Ω[i]'hi = k
  · rw [ite_eq_left h1, ite_eq_left (Or.inr h1.symm)]
  · rw [ite_eq_right h1]
    by_cases h2 : k ∈ Ω.take i
    · rw [ite_eq_left h2, ite_eq_left (Or.inl h2)]
    · rw [ite_eq_right h2, ite_eq_right (by rintro (h | h); exact h2 h; exact h1 h.symm)]

private lemma omFlagList_full_get (nJ : ℕ) (Ω : List ℕ) {v : ℕ} (hv : v < nJ) :
    (omFlagList nJ Ω Ω.length)[v]'(by rw [omFlagList_length]; exact hv) =
      if v ∈ Ω then 1 else 0 := by
  simp [omFlagList]

private lemma intact_loop_model {F₀_simp : Graph} {alive : List ℕ} {n₀ v : ℕ}
    (hSh_s : F₀_simp.IsSimple) (hSh_n : F₀_simp.n = n₀)
    (_hlen : alive.length = n₀) (_hbin : ∀ w < n₀, alive.getD w 0 = 0 ∨ alive.getD w 0 = 1)
    (_hv : v < n₀) :
    (∀ u ∈ incNbrList F₀_simp v, alive.getD u 0 = 1) ↔
      (∀ u < n₀, F₀_simp.adj.Adj v u → u ∈ aliveFinset alive n₀) := by
  constructor
  · intro h u hu hadj
    have hmem : u ∈ incNbrList F₀_simp v := (mem_incNbrList_iff_adj_simple hSh_s).mpr hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, h u hmem⟩
  · intro h u hu
    have hadj : F₀_simp.adj.Adj v u := (mem_incNbrList_iff_adj_simple hSh_s).mp hu
    have hu_lt : u < n₀ := by
      obtain ⟨_, e, he, hJ⟩ := hadj
      have hlt := hSh_s.1 e he
      rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> wr_omega
    exact (Finset.mem_filter.mp (h u hu_lt hadj)).2

private noncomputable def survPrefix (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) (j : ℕ) :
    List (Fin (rimAugGraph J Ω).m) :=
  open Classical in
  ((List.finRange (rimAugGraph J Ω).m).take j).filter fun e =>
    decide (((rimAugGraph J Ω).edge e).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge e).2 ∈ V_F)

private lemma survPrefix_zero (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    survPrefix J Ω V_F 0 = [] := by
  simp [survPrefix]

private lemma survPrefix_full (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) :
    survPrefix J Ω V_F (rimAugGraph J Ω).m = survivingRimEdges J Ω V_F := by
  unfold survPrefix survivingRimEdges
  rw [List.take_of_length_le (by simp)]

private lemma survPrefix_succ (J : Graph) (Ω : List ℕ) (V_F : Finset ℕ) {j : ℕ}
    (hj : j < (rimAugGraph J Ω).m) :
    survPrefix J Ω V_F (j + 1) =
      if ((rimAugGraph J Ω).edge ⟨j, hj⟩).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge ⟨j, hj⟩).2 ∈ V_F
      then survPrefix J Ω V_F j ++ [⟨j, hj⟩]
      else survPrefix J Ω V_F j := by
  classical
  unfold survPrefix
  have htake : (List.finRange (rimAugGraph J Ω).m).take (j + 1) =
      (List.finRange (rimAugGraph J Ω).m).take j ++ [⟨j, hj⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hj])]
    simp
  rw [htake, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : ((rimAugGraph J Ω).edge ⟨j, hj⟩).1 ∈ V_F ∧ ((rimAugGraph J Ω).edge ⟨j, hj⟩).2 ∈ V_F
  · rw [decide_eq_true h, ite_eq_left h]; rfl
  · rw [decide_eq_false h, ite_eq_right h]; simp

set_option maxHeartbeats 1600000 in
public theorem buildRimQuery_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some buildRimQuery) :
    Meets w P f (buildRimQuerySpec w) := by
  classical
  sep_enter a with hS hSh_s hSh_n hSh_adj hal_len hal_bin hsF hf0F hoF hnbF halF hhF hmF hw6
  wr_set J := a.S.graph
  wr_set Ω := a.S.sites
  wr_set F₀ := rimAugGraph J Ω
  wr_set V_F := aliveFinset a.alive F₀.n
  wr_set L := rimQueryLabelled J Ω V_F
  wr_set surv := survivingRimEdges J Ω V_F
  wr_set mMax := F₀.m + J.n
  have hF0_val := rimAugGraph_isValid hS
  have hF0_n : F₀.n = J.n + 1 := rimAugGraph_n J Ω
  have hF0_m : F₀.m = J.m + Ω.length + Ω.length := rimAugGraph_m J Ω
  have hL_m : L.graph.m = surv.length + J.n := by
    change (surv.map F₀.edge ++ (List.range J.n).map fun v => (freshHub J, v)).length = surv.length + J.n
    simp
  have hsurv_le : surv.length ≤ F₀.m := by
    unfold surv survivingRimEdges; exact (List.length_filter_le _ _).trans (by simp [F₀])
  have htot_simp : start (incNbrList a.F₀_simp) F₀.n = 2 * a.F₀_simp.m := by
    rw [← hSh_n]; simpa [Nat.two_mul] using start_incNbrList_eq hSh_s.1
  have htot_ec0 : (edgeCells F₀.edges).length = 2 * F₀.m := by
    rw [length_edgeCells]; simp [Graph.m]; wr_omega
  sep_apply society_encode_split a.S sAddr
  sep_apply graph_encode_split F₀ f0Addr
  -- Split `Assn.free h (buildRimQuerySpace J Ω + a.r)` into header + 5 arrays + `a.r`.
  have hsp_split : Assn.free h (buildRimQuerySpace J Ω + a.r) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) *
      Assn.list (h + 5) (List.replicate (2 * mMax) 0) *
      Assn.list (h + 5 + mMax + mMax) (List.replicate (J.n + 2) 0) *
      Assn.list (h + 5 + mMax + mMax + J.n + 2) (List.replicate mMax 0) *
      Assn.list (h + 5 + mMax + mMax + J.n + 2 + mMax) (List.replicate F₀.m 0) *
      Assn.list (h + 5 + mMax + mMax + J.n + 2 + mMax + F₀.m) (omFlagList J.n Ω 0) *
      Assn.free (h + buildRimQuerySpace J Ω) a.r := by
    have h1 := Assn.free_add' h 1 (1 + (1 + (1 + (1 + (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r)))))))))
    have h2 := Assn.free_add' (h + 1) 1 (1 + (1 + (1 + (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r))))))))
    have h3 := Assn.free_add' (h + 1 + 1) 1 (1 + (1 + (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r)))))))
    have h4 := Assn.free_add' (h + 1 + 1 + 1) 1 (1 + (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r))))))
    have h5 := Assn.free_add' (h + 1 + 1 + 1 + 1) 1 (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r)))))
    have h6 := Assn.free_add' (h + 1 + 1 + 1 + 1 + 1) (2 * mMax) ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r))))
    have h7 := Assn.free_add' (h + 1 + 1 + 1 + 1 + 1 + 2 * mMax) (J.n + 2) (mMax + (F₀.m + (J.n + a.r)))
    have h8 := Assn.free_add' (h + 1 + 1 + 1 + 1 + 1 + 2 * mMax + (J.n + 2)) mMax (F₀.m + (J.n + a.r))
    have h9 := Assn.free_add' (h + 1 + 1 + 1 + 1 + 1 + 2 * mMax + (J.n + 2) + mMax) F₀.m (J.n + a.r)
    have h10 := Assn.free_add' (h + 1 + 1 + 1 + 1 + 1 + 2 * mMax + (J.n + 2) + mMax + F₀.m) J.n a.r
    have hF0_m_eq : (rimAugGraph J Ω).m = F₀.m := rfl
    rw [show buildRimQuerySpace J Ω + a.r =
          1 + (1 + (1 + (1 + (1 + (2 * mMax + ((J.n + 2) + (mMax + (F₀.m + (J.n + a.r))))))))) by
        unfold buildRimQuerySpace; dsimp only [mMax]; wr_omega,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    simp only [Assn.free, List.replicate_one, Assn.list_singleton, omFlagList_zero]
    rw [show h + 1 + 1 = h + 2 by wr_omega, show h + 2 + 1 = h + 3 by wr_omega,
        show h + 3 + 1 = h + 4 by wr_omega, show h + 4 + 1 = h + 5 by wr_omega,
        show h + 5 + 2 * mMax = h + 5 + mMax + mMax by wr_omega,
        show h + 5 + mMax + mMax + (J.n + 2) = h + 5 + mMax + mMax + J.n + 2 by wr_omega,
        show h + 5 + mMax + mMax + J.n + 2 + mMax + F₀.m + J.n = h + buildRimQuerySpace J Ω by
          unfold buildRimQuerySpace; dsimp only [mMax]; wr_omega]
    ac_rfl
  sep_apply hsp_split
  -- Header setup statements
  have hF0_m_eq0 : (rimAugGraph J Ω).m = F₀.m := rfl
  have hJn_eq : a.S.graph.n = J.n := rfl
  have hJm_eq : a.S.graph.m = J.m := rfl
  have hOm_eq : a.S.sites.length = Ω.length := rfl
  have hhF_exp : h + (7 + 4 * F₀.m + 5 * J.n) + a.r < 2 ^ w := by
    unfold buildRimQuerySpace at hhF; exact hhF
  sep_step; try subst nJ
  sep_step; try subst mJ
  sep_step; try subst omPos
  sep_step; try subst omLen
  sep_step
  sep_step; try subst mMax_1
  sep_step
  sep_step; try subst vlAddr
  sep_step; try subst elAddr
  sep_step; try subst origAddr
  sep_step; try subst onOm
  -- Loop 1: `for i in 0 .. omLen { v := mem[omPos + 1 + i]; mem[onOm + v] := 1 }`
  wr_set eA := h + 5
  wr_set vlA := eA + mMax + mMax
  wr_set elA := vlA + J.n + 2
  wr_set origA := elA + mMax
  wr_set onOmA := origA + F₀.m
  have hF0_m_eq : (rimAugGraph J Ω).m = F₀.m := rfl
  have hcost_eq : buildRimQueryCost J Ω a.F₀_simp =
      200 * (J.n + F₀.m + a.F₀_simp.m + Ω.length + 1) + 300 := rfl
  have hst0 : start (incNbrList a.F₀_simp) 0 = 0 := rfl
  sep_for (fun i (vv : ℕ) =>
    (⟨[sAddr, f0Addr, oS, nbS, aliveAddr, h, J.n, J.m, sAddr + 2 + (J.m + J.m), Ω.length,
       F₀.m, mMax, eA, vlA, elA, origA, onOmA, i, vv, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      i ≤ Ω.length,
      25 * (Ω.length - i) + 180 * J.n + 140 * F₀.m + 100 * a.F₀_simp.m + 240,
      [sAddr ↦ J.n, sAddr + 1 ↦ J.m, Assn.list (sAddr + 2) (edgeCells J.edges),
       sAddr + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (sAddr + 2 + (J.m + J.m) + 1) Ω,
       f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
       Assn.adj oS nbS F₀.n (incNbrList a.F₀_simp), Assn.list aliveAddr a.alive,
       h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0, h + 4 ↦ 0,
       Assn.list eA (List.replicate (2 * mMax) 0),
       Assn.list vlA (List.replicate (J.n + 2) 0),
       Assn.list elA (List.replicate mMax 0),
       Assn.list origA (List.replicate F₀.m 0),
       Assn.list onOmA (omFlagList J.n Ω i),
       Assn.free (h + buildRimQuerySpace J Ω) a.r]⟩ : SInv))
    with vv
  · have hv_lt : Ω[i]'hhi < J.n := hS.2.2 _ (List.getElem_mem hhi)
    have hom_len : (omFlagList J.n Ω i).length = J.n := omFlagList_length J.n Ω i
    sep_step
    sep_step
    rw [omFlagList_set J.n Ω hhi hv_lt]
  · -- Loop 2: `for v in 0 .. nJ` computing `vlAddr[0 .. nJ - 1]`
    sep_apply (adj_eq oS nbS F₀.n (incNbrList a.F₀_simp)).symm
    have hvl0 : List.replicate (J.n + 2) 0 =
        (List.range 0).map (rimQueryVLab J Ω V_F) ++ List.replicate (J.n + 2 - 0) 0 := by simp
    rw [hvl0]
    sep_for (fun v (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[sAddr, f0Addr, oS, nbS, aliveAddr, h, J.n, J.m, sAddr + 2 + (J.m + J.m), Ω.length,
         F₀.m, mMax, eA, vlA, elA, origA, onOmA, Ω.length, v,
         tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2.1,
         tmp.2.2.2.2.2.2.1, tmp.2.2.2.2.2.2.2, 0, 0, 0, 0, 0, 0],
        v ≤ J.n,
        80 * (J.n - v) + 45 * (2 * a.F₀_simp.m - start (incNbrList a.F₀_simp) v) +
          110 * F₀.m + 65 * J.n + 160,
        [sAddr ↦ J.n, sAddr + 1 ↦ J.m, Assn.list (sAddr + 2) (edgeCells J.edges),
         sAddr + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (sAddr + 2 + (J.m + J.m) + 1) Ω,
         f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
         Assn.list oS (offsets F₀.n (incNbrList a.F₀_simp)),
         Assn.list nbS (targets F₀.n (incNbrList a.F₀_simp)),
         Assn.list aliveAddr a.alive,
         h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0, h + 4 ↦ 0,
         Assn.list eA (List.replicate (2 * mMax) 0),
         Assn.list vlA ((List.range v).map (rimQueryVLab J Ω V_F) ++ List.replicate (J.n + 2 - v) 0),
         Assn.list elA (List.replicate mMax 0),
         Assn.list origA (List.replicate F₀.m 0),
         Assn.list onOmA (omFlagList J.n Ω Ω.length),
         Assn.free (h + buildRimQuerySpace J Ω) a.r]⟩ : SInv))
      with ⟨avv, lov, hiv, intv, idxv, uv, auv, isomv⟩
    · have hv_Fn : v < F₀.n := by wr_omega
      have hv_al : v < a.alive.length := by rw [hal_len]; exact hv_Fn
      have hpre_vl : ((List.range v).map (rimQueryVLab J Ω V_F)).length = v := by simp
      have hst_succ : start (incNbrList a.F₀_simp) (v + 1) =
          start (incNbrList a.F₀_simp) v + (incNbrList a.F₀_simp v).length :=
        start_succ (incNbrList a.F₀_simp) v
      have hst_le : start (incNbrList a.F₀_simp) (v + 1) ≤ 2 * a.F₀_simp.m := by
        rw [← htot_simp]; exact start_mono (incNbrList a.F₀_simp) (by wr_omega)
      have hoffs_len : (offsets F₀.n (incNbrList a.F₀_simp)).length = F₀.n + 1 := length_offsets ..
      have htargs_len : (targets F₀.n (incNbrList a.F₀_simp)).length = 2 * a.F₀_simp.m := by
        rw [length_targets, htot_simp]
      sep_step
      have hav_get : av = a.alive.getD v 0 := by rw [hav, ← List.getD_eq_getElem _ 0 hv_al]
      sep_step
      · -- `av ≠ 0` (surviving vertex `v ∈ V_F`)
        have hv_VF : v ∈ V_F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_Fn,
          (hal_bin v hv_Fn).resolve_left (by rw [← hav_get]; exact hcond)⟩
        sep_step; sep_step; sep_step; sep_step
        wr_set lo0 := start (incNbrList a.F₀_simp) v
        wr_set hi0 := lo0 + (incNbrList a.F₀_simp v).length
        have hlo_eq : lo = lo0 := by
          rw [hlo_1, ← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
        have hhi_eq : hi = hi0 := by
          rw [hhi_1, ← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), hst_succ]
        subst hlo_eq; subst hhi_eq
        wr_set deg0 := (incNbrList a.F₀_simp v).length
        sep_step; sep_step; sep_step; sep_step; sep_step
        rw [show hi0 - lo0 = deg0 by wr_omega]
        -- Inner `for idx in 0 .. deg0`
        sep_for (fun idx (tmp' : ℕ × ℕ) =>
          let ok_j : ℕ := if ∀ u ∈ (incNbrList a.F₀_simp v).take idx, a.alive.getD u 0 = 1 then 1 else 0
          (⟨[sAddr, f0Addr, oS, nbS, aliveAddr, h, J.n, J.m, sAddr + 2 + (J.m + J.m), Ω.length,
             F₀.m, mMax, eA, vlA, elA, origA, onOmA, Ω.length, v,
             av, lo0, deg0, ok_j, idx, tmp'.1, tmp'.2, isomv, 0, 0, 0, 0, 0, 0],
            idx ≤ deg0,
            25 * (deg0 - idx) + 80 * (J.n - (v + 1)) + 45 * (2 * a.F₀_simp.m - hi0) +
              110 * F₀.m + 65 * J.n + 180,
            [sAddr ↦ J.n, sAddr + 1 ↦ J.m, Assn.list (sAddr + 2) (edgeCells J.edges),
             sAddr + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (sAddr + 2 + (J.m + J.m) + 1) Ω,
             f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
             Assn.list oS (offsets F₀.n (incNbrList a.F₀_simp)),
             Assn.list nbS (targets F₀.n (incNbrList a.F₀_simp)),
             Assn.list aliveAddr a.alive,
             h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0, h + 4 ↦ 0,
             Assn.list eA (List.replicate (2 * mMax) 0),
             Assn.list vlA ((List.range v).map (rimQueryVLab J Ω V_F) ++ List.replicate (J.n + 2 - v) 0),
             Assn.list elA (List.replicate mMax 0),
             Assn.list origA (List.replicate F₀.m 0),
             Assn.list onOmA (omFlagList J.n Ω Ω.length),
             Assn.free (h + buildRimQuerySpace J Ω) a.r]⟩ : SInv))
          with ⟨uv', auv'⟩
        · have hget_nb : (targets F₀.n (incNbrList a.F₀_simp))[lo0 + idx]'(by wr_omega) =
              (incNbrList a.F₀_simp v)[idx]'hhi_2 := by
            rw [← List.getD_eq_getElem _ 0,
                targets_getD (n := F₀.n) (G := incNbrList a.F₀_simp) hv_Fn hhi_2,
                List.getD_eq_getElem _ _ hhi_2]
          wr_set u0 := (incNbrList a.F₀_simp v)[idx]'hhi_2
          have hu0_Fn : u0 < F₀.n := by
            have hadj := (mem_incNbrList_iff_adj_simple hSh_s).mp (List.getElem_mem hhi_2)
            obtain ⟨_, e, he, hJ⟩ := hadj
            have hlt := hSh_s.1 e he
            dsimp only [u0]
            rcases hJ with ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [← h2]; wr_omega
            · rw [← h1]; wr_omega
          have hu0_al : u0 < a.alive.length := by rw [hal_len]; exact hu0_Fn
          sep_step
          have hu_eq : u = u0 := by rw [hu, hget_nb]
          subst hu_eq
          sep_step
          have hau_get : au = a.alive.getD u0 0 := by rw [hau, ← List.getD_eq_getElem _ 0 hu0_al]
          have htake_j : (incNbrList a.F₀_simp v).take (idx + 1) =
              (incNbrList a.F₀_simp v).take idx ++ [u0] :=
            List.take_succ_eq_append_getElem hhi_2
          sep_step
          · -- `au ≠ 0` -> `u0` is alive
            have hu0_1 : a.alive.getD u0 0 = 1 :=
              (hal_bin u0 hu0_Fn).resolve_left (by rw [← hau_get]; exact hcond_1)
            sep_step; sep_step
            by_cases h1 : ∀ u ∈ (incNbrList a.F₀_simp v).take idx, a.alive.getD u 0 = 1
            · rw [ite_eq_left h1, ite_eq_left (by
                rw [htake_j]; intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact h1 x hx
                · simp only [List.mem_singleton] at hx; rw [hx]; exact hu0_1)]
            · rw [ite_eq_right h1, ite_eq_right (fun h => h1 fun x hx => h x (by rw [htake_j]; exact List.mem_append_left _ hx))]
          · -- `au = 0` -> `intact := 0`
            have hu0_0 : a.alive.getD u0 0 = 0 := by rw [← hau_get]; exact hcond_1
            sep_step; sep_step
            rw [ite_eq_right (fun h => by have := h u0 (by rw [htake_j]; simp); wr_omega)]
        · -- Inner loop exit (`idx = deg0`)
          have htake_full : (incNbrList a.F₀_simp v).take deg0 = incNbrList a.F₀_simp v :=
            List.take_length
          have hom_len : (omFlagList J.n Ω Ω.length).length = J.n := omFlagList_length J.n Ω Ω.length
          sep_step; sep_step
          have hisOm_eq : isOm = if v ∈ Ω then 1 else 0 := by
            rw [hisOm, omFlagList_full_get J.n Ω hhi]
          have hlab_le4 : 1 + (if ∀ w ∈ (incNbrList a.F₀_simp v).take deg0, a.alive.getD w 0 = 1 then 1 else 0) +
              (if ∀ w ∈ (incNbrList a.F₀_simp v).take deg0, a.alive.getD w 0 = 1 then 1 else 0) + isOm ≤ 4 := by
            rw [hisOm_eq]; split_ifs <;> wr_omega
          have hlab_eq : 1 + (if ∀ w ∈ (incNbrList a.F₀_simp v).take deg0, a.alive.getD w 0 = 1 then 1 else 0) +
              (if ∀ w ∈ (incNbrList a.F₀_simp v).take deg0, a.alive.getD w 0 = 1 then 1 else 0) + isOm =
              rimQueryVLab J Ω V_F v := by
            rw [htake_full, hisOm_eq]
            have hint_iff : (∀ w ∈ incNbrList a.F₀_simp v, a.alive.getD w 0 = 1) ↔
                (∀ u < F₀.n, F₀.adj.Adj v u → u ∈ V_F) := by
              rw [intact_loop_model hSh_s hSh_n hal_len hal_bin hv_Fn, hSh_adj]
            unfold rimQueryVLab freshHub outerHub
            rw [ite_eq_right (by wr_omega : v ≠ J.n + 1), ite_eq_left hv_VF,
                ite_eq_right (by wr_omega : v ≠ J.n)]
            by_cases hint : ∀ w ∈ incNbrList a.F₀_simp v, a.alive.getD w 0 = 1
            · rw [ite_eq_left hint, ite_eq_left (hint_iff.mp hint)]
              by_cases hom : v ∈ Ω <;> simp [hom]
            · rw [ite_eq_right hint, ite_eq_right (fun h => hint (hint_iff.mpr h))]
              by_cases hom : v ∈ Ω <;> simp [hom]
          sep_step
          rw [list_set_pad_one_at hpre_vl (by wr_omega), hlab_eq,
              show (List.range v).map (rimQueryVLab J Ω V_F) ++ [rimQueryVLab J Ω V_F v] =
                (List.range (v + 1)).map (rimQueryVLab J Ω V_F) by
                rw [List.range_succ, List.map_append, List.map_singleton],
              show J.n + 2 - v - 1 = J.n + 2 - (v + 1) by wr_omega]
          sep_step
      · -- `av = 0` (`v ∉ V_F`)
        have hv_notVF : v ∉ V_F := fun h => by
          have := (Finset.mem_filter.mp h).2; rw [← hav_get] at this; wr_omega
        have hlab0 : rimQueryVLab J Ω V_F v = 0 := by
          unfold rimQueryVLab freshHub
          rw [ite_eq_right (by wr_omega : v ≠ J.n + 1), ite_eq_right hv_notVF]
        sep_step
        rw [list_set_pad_one_at hpre_vl (by wr_omega), ← hlab0,
            show (List.range v).map (rimQueryVLab J Ω V_F) ++ [rimQueryVLab J Ω V_F v] =
              (List.range (v + 1)).map (rimQueryVLab J Ω V_F) by
              rw [List.range_succ, List.map_append, List.map_singleton],
            show J.n + 2 - v - 1 = J.n + 2 - (v + 1) by wr_omega]
        sep_step
    · -- Loop 2 exit (`v = J.n`): fold `adj` back, set `vlAddr[nJ]` and `vlAddr[nJ + 1]`
      sep_apply adj_eq oS nbS F₀.n (incNbrList a.F₀_simp)
      have hnJ_al : J.n < a.alive.length := by rw [hal_len, hF0_n]; wr_omega
      have hpre_nJ : ((List.range J.n).map (rimQueryVLab J Ω V_F)).length = J.n := by simp
      sep_step
      have haHub_get : aHub = a.alive.getD J.n 0 := by rw [haHub, ← List.getD_eq_getElem _ 0 hnJ_al]
      have hhub_val_set : ∀ (val : ℕ), val = rimQueryVLab J Ω V_F J.n →
          (((List.range J.n).map (rimQueryVLab J Ω V_F) ++ List.replicate (J.n + 2 - J.n) 0).set J.n val).set (J.n + 1) 6 =
            L.vLabel := fun val hval => by
        rw [list_set_pad_two_at hpre_nJ (by wr_omega), hval]
        have h6 : (6 : ℕ) = rimQueryVLab J Ω V_F (J.n + 1) := by
          unfold rimQueryVLab freshHub; simp
        rw [h6, show J.n + 2 - J.n - 2 = 0 by wr_omega, List.replicate_zero, List.append_nil]
        change (List.range J.n).map (rimQueryVLab J Ω V_F) ++ [rimQueryVLab J Ω V_F J.n, rimQueryVLab J Ω V_F (J.n + 1)] =
          (List.range (J.n + 2)).map (rimQueryVLab J Ω V_F)
        rw [show J.n + 2 = (J.n + 1) + 1 by wr_omega, List.range_succ, List.range_succ,
            List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc]
        rfl
      have hhub_val : 5 * aHub = rimQueryVLab J Ω V_F J.n := by
        unfold rimQueryVLab freshHub outerHub
        rw [ite_eq_right (by wr_omega : J.n ≠ J.n + 1)]
        rcases hal_bin J.n (by wr_omega) with h0 | h1
        · have hnot : J.n ∉ V_F := fun h => by
            have := (Finset.mem_filter.mp h).2; wr_omega
          rw [ite_eq_right hnot, haHub_get, h0]
        · have hin : J.n ∈ V_F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), h1⟩
          rw [ite_eq_left hin, ite_eq_left rfl, haHub_get, h1]
      have h5aHub_lt : 5 * aHub < 2 ^ w := by
        rcases hal_bin J.n (by wr_omega) with h0 | h1
        · rw [haHub_get, h0]; wr_omega
        · rw [haHub_get, h1]; wr_omega
      sep_step; sep_step
      rw [hhub_val_set (5 * aHub) hhub_val]
      -- Loop 3: `mSurv := 0; mJOm := mJ + omLen; for j in 0 .. m0`
      have hst_nJ : start (incNbrList a.F₀_simp) J.n ≤ 2 * a.F₀_simp.m := by
        rw [← htot_simp]; exact start_mono (incNbrList a.F₀_simp) (by wr_omega)
      sep_step; sep_step
      subst mJOm
      have heA0 : List.replicate (2 * mMax) 0 =
          edgeCells ((survPrefix J Ω V_F 0).map F₀.edge) ++
            List.replicate (2 * mMax - 2 * (survPrefix J Ω V_F 0).length) 0 := by
        simp [survPrefix_zero, edgeCells]
      have helA0 : List.replicate mMax 0 =
          ((survPrefix J Ω V_F 0).map fun e =>
            if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
          List.replicate (mMax - (survPrefix J Ω V_F 0).length) 0 := by
        simp [survPrefix_zero]
      have horigA0 : List.replicate F₀.m 0 =
          (survPrefix J Ω V_F 0).map Fin.val ++
          List.replicate (F₀.m - (survPrefix J Ω V_F 0).length) 0 := by
        simp [survPrefix_zero]
      rw [heA0, helA0, horigA0]
      sep_for (fun j (tmp3 : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let sp := survPrefix J Ω V_F j
        (⟨[sAddr, f0Addr, oS, nbS, aliveAddr, h, J.n, J.m, sAddr + 2 + (J.m + J.m), Ω.length,
           F₀.m, mMax, eA, vlA, elA, origA, onOmA, Ω.length, tmp3.1,
           tmp3.2.1, lov, hiv, intv, idxv, tmp3.2.2.1, tmp3.2.2.2.1, isomv, aHub,
           sp.length, J.m + Ω.length, j, tmp3.2.2.2.2, 0],
          j ≤ F₀.m,
          90 * (F₀.m - j) + 50 * J.n + 80,
          [sAddr ↦ J.n, sAddr + 1 ↦ J.m, Assn.list (sAddr + 2) (edgeCells J.edges),
           sAddr + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (sAddr + 2 + (J.m + J.m) + 1) Ω,
           f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
           Assn.adj oS nbS F₀.n (incNbrList a.F₀_simp), Assn.list aliveAddr a.alive,
           h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0, h + 4 ↦ 0,
           Assn.list eA (edgeCells (sp.map F₀.edge) ++ List.replicate (2 * mMax - 2 * sp.length) 0),
           Assn.list vlA L.vLabel,
           Assn.list elA ((sp.map fun e => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
             List.replicate (mMax - sp.length) 0),
           Assn.list origA (sp.map Fin.val ++ List.replicate (F₀.m - sp.length) 0),
           Assn.list onOmA (omFlagList J.n Ω Ω.length),
           Assn.free (h + buildRimQuerySpace J Ω) a.r]⟩ : SInv))
        with ⟨vv3, avv3, uv3, auv3, okv3⟩
      · wr_set sp := survPrefix J Ω V_F j
        have hj_lt : j < F₀.edges.length := hhi
        wr_set ej := F₀.edges[j]'hj_lt
        have hej_eq : F₀.edge ⟨j, hj_lt⟩ = ej := rfl
        have hej_val := hF0_val ej (List.getElem_mem hj_lt)
        have hsp_le : sp.length ≤ j := by
          unfold sp survPrefix; exact (List.length_filter_le _ _).trans (by simp)
        have hu_ec : (edgeCells F₀.edges)[j + j]'(by rw [htot_ec0]; wr_omega) = ej.1 :=
          edgeCells_getElem_even F₀.edges hj_lt
        have hv_ec : (edgeCells F₀.edges)[j + j + 1]'(by rw [htot_ec0]; wr_omega) = ej.2 :=
          edgeCells_getElem_odd F₀.edges hj_lt
        sep_step; sep_step
        have hu_eq : u = ej.1 := by rw [hu, hu_ec]
        have hv_eq : v = ej.2 := by rw [hv, hv_ec]
        subst hu_eq; subst hv_eq
        have hu_al : ej.1 < a.alive.length := by rw [hal_len]; exact hej_val.1
        have hv_al : ej.2 < a.alive.length := by rw [hal_len]; exact hej_val.2
        sep_step; sep_step
        have hau_get : au = a.alive.getD ej.1 0 := by rw [hau, ← List.getD_eq_getElem _ 0 hu_al]
        have hav_get : av = a.alive.getD ej.2 0 := by rw [hav, ← List.getD_eq_getElem _ 0 hv_al]
        have hprod_lt : au * av < 2 ^ w := by
          rcases hal_bin ej.1 hej_val.1 with h1 | h1 <;> rcases hal_bin ej.2 hej_val.2 with h2 | h2 <;>
            rw [hau_get, hav_get, h1, h2] <;> wr_omega
        sep_step
        sep_step
        · -- `ok ≠ 0`
          have hmem : ej.1 ∈ V_F ∧ ej.2 ∈ V_F :=
            (alive_prod_ne_zero hal_len hal_bin hej_val.1 hej_val.2).mp (by rw [← hau_get, ← hav_get]; exact hcond)
          have hsp' : survPrefix J Ω V_F (j + 1) = sp ++ [⟨j, hj_lt⟩] := by
            rw [survPrefix_succ J Ω V_F hj_lt, show (rimAugGraph J Ω).edge ⟨j, hj_lt⟩ = ej from hej_eq, ite_eq_left hmem]
          have hsp'_len : (survPrefix J Ω V_F (j + 1)).length = sp.length + 1 := by
            rw [hsp', List.length_append, List.length_singleton]
          have heA_len : (edgeCells (sp.map F₀.edge)).length = sp.length + sp.length := by
            rw [length_edgeCells, List.length_map]
          have helA_len : (sp.map fun e => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2).length = sp.length := by
            simp
          have horigA_len : (sp.map Fin.val).length = sp.length := by simp
          sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
          rw [list_set_pad_two_at heA_len (by wr_omega), list_set_pad_one_at horigA_len (by wr_omega)]
          have heA_upd : (edgeCells (sp.map F₀.edge) ++ [ej.1, ej.2]) ++ List.replicate (2 * mMax - 2 * sp.length - 2) 0 =
              edgeCells ((survPrefix J Ω V_F (j + 1)).map F₀.edge) ++
                List.replicate (2 * mMax - 2 * (survPrefix J Ω V_F (j + 1)).length) 0 := by
            rw [hsp', List.map_append, List.map_singleton, edgeCells_append, hej_eq, edgeCells_singleton,
                List.length_append, List.length_singleton]
            congr 2
          have horigA_upd : (sp.map Fin.val ++ [j]) ++ List.replicate (F₀.m - sp.length - 1) 0 =
              (survPrefix J Ω V_F (j + 1)).map Fin.val ++
                List.replicate (F₀.m - (survPrefix J Ω V_F (j + 1)).length) 0 := by
            rw [hsp', List.map_append, List.map_singleton, List.length_append, List.length_singleton]
            congr 2
          rw [heA_upd, horigA_upd]
          have hel_finish : ∀ (val : ℕ),
              val = (if j < J.m then 0 else if j < J.m + Ω.length then 1 else 2) →
              ((sp.map fun (e : Fin F₀.m) => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
                List.replicate (mMax - sp.length) 0).set sp.length val =
              ((survPrefix J Ω V_F (j + 1)).map fun (e : Fin F₀.m) =>
                  if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
                List.replicate (mMax - (survPrefix J Ω V_F (j + 1)).length) 0 := fun val hval => by
            rw [list_set_pad_one_at helA_len (by wr_omega),
                hval, hsp', List.map_append, List.map_singleton, List.length_append, List.length_singleton]
            congr 2
          -- `if j < mJ { ... } else { if j < mJOm { ... } else { ... } }; mSurv := mSurv + 1; skip`
          sep_step; sep_step
          · -- `j < mJ` -> write `0`
            sep_step
            rw [hel_finish 0 (by rw [ite_eq_left hcond_1])]
            sep_step; sep_step
          · -- `¬ j < mJ` -> `if j < mJ + omLen`
            sep_step
            · -- `j < mJ + omLen` -> write `1`
              sep_step
              rw [hel_finish 1 (by rw [ite_eq_right (by wr_omega), ite_eq_left hcond_2])]
              sep_step; sep_step
            · -- `≥ mJ + omLen` -> write `2`
              sep_step
              rw [hel_finish 2 (by rw [ite_eq_right (by wr_omega), ite_eq_right (by wr_omega)])]
              sep_step; sep_step
        · -- `ok = 0`
          have hnot : ¬ (ej.1 ∈ V_F ∧ ej.2 ∈ V_F) := fun hm =>
            ((alive_prod_ne_zero hal_len hal_bin hej_val.1 hej_val.2).mpr hm) (by rw [← hau_get, ← hav_get]; exact hcond)
          have hsp' : survPrefix J Ω V_F (j + 1) = sp := by
            rw [survPrefix_succ J Ω V_F hj_lt, show (rimAugGraph J Ω).edge ⟨j, hj_lt⟩ = ej from hej_eq, ite_eq_right hnot]
          sep_step
          rw [← hsp']
          sep_step
      · -- Loop 3 exit (`j = F₀.m`): Loop 4 appends fresh-hub spokes `(J.n + 1, v)` for `v in 0 .. J.n`
        rw [survPrefix_full J Ω V_F]
        have heA_sp0 : edgeCells (surv.map F₀.edge) ++ List.replicate (2 * mMax - 2 * surv.length) 0 =
            edgeCells (surv.map F₀.edge ++ (List.range 0).map fun w => (freshHub J, w)) ++
              List.replicate (2 * mMax - 2 * (surv.length + 0)) 0 := by
          simp
        have helA_sp0 : (surv.map fun e => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
            List.replicate (mMax - surv.length) 0 =
            ((surv.map fun e => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
              List.replicate 0 3) ++ List.replicate (mMax - (surv.length + 0)) 0 := by
          simp
        rw [heA_sp0, helA_sp0]
        sep_for (fun v (kv : ℕ) =>
          (⟨[sAddr, f0Addr, oS, nbS, aliveAddr, h, J.n, J.m, sAddr + 2 + (J.m + J.m), Ω.length,
             F₀.m, mMax, eA, vlA, elA, origA, onOmA, Ω.length, v,
             avv3, lov, hiv, intv, idxv, uv3, auv3, isomv, aHub,
             surv.length, J.m + Ω.length, F₀.m, okv3, kv],
            v ≤ J.n,
            35 * (J.n - v) + 50,
            [sAddr ↦ J.n, sAddr + 1 ↦ J.m, Assn.list (sAddr + 2) (edgeCells J.edges),
             sAddr + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (sAddr + 2 + (J.m + J.m) + 1) Ω,
             f0Addr ↦ F₀.n, f0Addr + 1 ↦ F₀.m, Assn.list (f0Addr + 2) (edgeCells F₀.edges),
             Assn.adj oS nbS F₀.n (incNbrList a.F₀_simp), Assn.list aliveAddr a.alive,
             h ↦ 0, h + 1 ↦ 0, h + 2 ↦ 0, h + 3 ↦ 0, h + 4 ↦ 0,
             Assn.list eA (edgeCells (surv.map F₀.edge ++ (List.range v).map fun w => (freshHub J, w)) ++
               List.replicate (2 * mMax - 2 * (surv.length + v)) 0),
             Assn.list vlA L.vLabel,
             Assn.list elA (((surv.map fun e => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
               List.replicate v 3) ++ List.replicate (mMax - (surv.length + v)) 0),
             Assn.list origA (surv.map Fin.val ++ List.replicate (F₀.m - surv.length) 0),
             Assn.list onOmA (omFlagList J.n Ω Ω.length),
             Assn.free (h + buildRimQuerySpace J Ω) a.r]⟩ : SInv))
          with kv
        · have he_pre : (edgeCells (surv.map F₀.edge ++ (List.range v).map fun w => (freshHub J, w))).length =
              surv.length + v + surv.length + v := by
            rw [length_edgeCells, List.length_append, List.length_map, List.length_map, List.length_range]; wr_omega
          have hel_pre : ((surv.map fun (e : Fin F₀.m) => if e.1 < J.m then 0 else if e.1 < J.m + Ω.length then 1 else 2) ++
              List.replicate v 3).length = surv.length + v := by
            simp
          sep_step
          try subst k
          sep_step; sep_step; sep_step
          · rw [list_set_pad_two_at he_pre (by wr_omega)]
            rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
                edgeCells_append (surv.map F₀.edge ++ (List.range v).map fun w => (freshHub J, w)),
                edgeCells_singleton]
            change _ = (edgeCells (surv.map F₀.edge ++ (List.range v).map fun w => (freshHub J, w)) ++ [J.n + 1, v]) ++ _
            congr 2
          · rw [list_set_pad_one_at hel_pre (by wr_omega), List.replicate_succ', ← List.append_assoc]
            congr 2
        · -- Final header stores, fold `S.encode` & `F₀.encode`, split trailing blocks, return `onOm + nJ`
          sep_step; sep_step; sep_step; sep_step; sep_step
          sep_apply (society_encode_split a.S sAddr).symm
          sep_apply (graph_encode_split F₀ f0Addr).symm
          sep_apply Assn.list_append eA (edgeCells L.graph.edges) (List.replicate (2 * mMax - 2 * (surv.length + J.n)) 0)
          sep_apply Assn.list_append elA L.eLabel (List.replicate (mMax - (surv.length + J.n)) 0)
          sep_apply Assn.list_append origA (surv.map Fin.val) (List.replicate (F₀.m - surv.length) 0)
          have hblk_e : Assn.list (eA + (edgeCells L.graph.edges).length) (List.replicate (2 * mMax - 2 * (surv.length + J.n)) 0) ≤
              Assn.block (eA + 2 * L.graph.m) (2 * mMax - 2 * L.graph.m) := by
            rw [length_edgeCells, show L.graph.edges.length = L.graph.m from rfl, hL_m,
                show eA + (surv.length + J.n + (surv.length + J.n)) = eA + 2 * (surv.length + J.n) by wr_omega]
            exact Assn.list_le_block List.length_replicate
          have hblk_el : Assn.list (elA + L.eLabel.length) (List.replicate (mMax - (surv.length + J.n)) 0) ≤
              Assn.block (elA + L.graph.m) (mMax - L.graph.m) := by
            have hle : L.eLabel.length = L.graph.m := by
              rw [hL_m]; simp [L, rimQueryLabelled]; rfl
            rw [hle, hL_m]; exact Assn.list_le_block List.length_replicate
          have hblk_orig : Assn.list (origA + (surv.map Fin.val).length) (List.replicate (F₀.m - surv.length) 0) ≤
              Assn.block (origA + surv.length) (F₀.m - surv.length) := by
            rw [List.length_map]; exact Assn.list_le_block List.length_replicate
          have hblk_om : Assn.list onOmA (omFlagList J.n Ω Ω.length) ≤
              Assn.block (origA + F₀.m) J.n :=
            Assn.list_le_block (omFlagList_length J.n Ω Ω.length)
          sep_apply hblk_e; sep_apply hblk_el; sep_apply hblk_orig; sep_apply hblk_om
          have honOm_eq : onOmA + J.n = h + buildRimQuerySpace J Ω := by
            unfold buildRimQuerySpace; dsimp only [onOmA, origA, elA, vlA, eA, mMax]; wr_omega
          sep_run

end MinorDecomp
