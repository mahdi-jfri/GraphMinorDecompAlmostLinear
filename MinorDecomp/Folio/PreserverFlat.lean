module

public import MinorDecomp.Folio.PreserverFlatMap
public import MinorDecomp.Folio.PreserverTopo
public import MinorDecomp.Folio.PreserverWall
public import MinorDecomp.Bridge.GM13Wall
public import MinorDecomp.Flpsz.Patch
public import GraphMinor.GM22.Explicit

import MinorDecomp.Society.LinkedBag
import MinorDecomp.Society.Disk
import MinorDecomp.Flpsz.FourWallCycles
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Treewidth Bound for `K_h`-Minor-Free Minimal Folio Preservers (`[KPS, Lemma 6.13]`)

This file proves the irrelevant-vertex treewidth bound for vertex-minimal simple
`(Finset.range k, δ)`-folio preservers `H` excluding a `K_h` minor (`2 ≤ h`):

* `preserverTwBound h k δ`: explicit computable treewidth bound built from `planarForcingBound`,
  `claim13AHeight`, `FlpszInstance.flpszQ GraphMinor.GM22.hBound`, and `topoDetailBound`.
* `computable_preserverTwBound`: `Computable` proof for `preserverTwBound`.
* `minimalPreserver_exists_treeDecomp`: if `H` is a vertex-minimal simple `(Finset.range k, δ)`-folio
  preserver with `k ≤ H.n`, `2 ≤ h`, and `¬ (Wall.completeGraph h).HasMinor H`, then `H` admits a
  tree decomposition of width at most `preserverTwBound h k δ`.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Section 1: Explicit computable treewidth bound -/

/-- Explicit computable treewidth bound for a vertex-minimal simple `(Finset.range k, δ)`-folio
preserver excluding a `K_h` minor (`2 ≤ h`). -/
def preserverTwBound (h k δ : ℕ) : ℕ :=
  let δ_star := topoDetailBound k δ
  let t_apex := max 1 (k + h.choose 2)
  let q := FlpszInstance.flpszQ GraphMinor.GM22.hBound δ_star t_apex
  let h_mid := 2 * (2 * q + 8)
  let Q := claim13AHeight h h_mid
  planarForcingBound ((2 * Q) * (2 * Q)) + k

private lemma primrec_choose2 : Primrec fun n : ℕ => n.choose 2 := by
  have heq : ∀ n : ℕ, n.choose 2 = n * (n - 1) / 2 := fun n => Nat.choose_two_right n
  exact (Primrec.nat_div.comp
    (Primrec.nat_mul.comp Primrec.id (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.const 2)).of_eq fun n => (heq n).symm

private lemma primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_flpszQ_GM22 :
    Computable fun p : ℕ × ℕ => FlpszInstance.flpszQ GraphMinor.GM22.hBound p.1 p.2 := by
  have hR : Computable fun p : ℕ × ℕ => FlpszInstance.flpszR GraphMinor.GM22.hBound p.1 p.2 := by
    unfold FlpszInstance.flpszR
    have harg : Computable fun p : ℕ × ℕ => 2 * (p.1 + p.2) :=
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to_comp
    have hadd1 : Computable fun y : ℕ => y + 1 :=
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1)).to_comp
    exact hadd1.comp (GraphMinor.GM22.hBound_computable.comp harg)
  have hEta : Computable fun p : ℕ × ℕ => FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2 := by
    unfold FlpszInstance.flpszEta
    have hf : Computable fun y : ℕ => 48 * (y + 2) :=
      (Primrec.nat_mul.comp (Primrec.const 48) (Primrec.nat_add.comp Primrec.id (Primrec.const 2))).to_comp
    exact hf.comp hR
  have hLam : Computable fun p : ℕ × ℕ => FlpszInstance.flpszLambda GraphMinor.GM22.hBound p.1 p.2 := by
    unfold FlpszInstance.flpszLambda
    have h1 : Computable fun p : ℕ × ℕ => 50 * (FlpszInstance.flpszR GraphMinor.GM22.hBound p.1 p.2 + 5) :=
      ((Primrec.nat_mul.comp (Primrec.const 50) (Primrec.nat_add.comp Primrec.id (Primrec.const 5))).to_comp).comp hR
    have h2 : Computable fun p : ℕ × ℕ => 2 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2 + 3 :=
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 3)).to_comp).comp hEta
    exact Primrec.nat_max.to_comp.comp h1 h2
  have hMu : Computable fun p : ℕ × ℕ => FlpszInstance.flpszMu p.1 p.2 := by
    unfold FlpszInstance.flpszMu
    have hexp : Primrec fun p : ℕ × ℕ => 13 * p.1 ^ 2 :=
      (Primrec.nat_mul.comp (Primrec.const 13)
        ((Primrec.nat_mul.comp Primrec.fst Primrec.fst).of_eq fun ⟨a, _⟩ => by simp [sq]))
    have hpow2 : Primrec fun p : ℕ × ℕ => 2 ^ (13 * p.1 ^ 2) :=
      primrec_pow.comp (Primrec.const 2) hexp
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hpow2 Primrec.snd) (Primrec.const 1)).to_comp
  unfold FlpszInstance.flpszQ
  have hbase1 : Computable fun p : ℕ × ℕ => p.2 + p.1 :=
    (Primrec.nat_add.comp Primrec.snd Primrec.fst).to_comp
  have hexp1 : Computable fun p : ℕ × ℕ => 33 * (p.2 ^ 2 + p.2 * p.1) :=
    (Primrec.nat_mul.comp (Primrec.const 33)
      (Primrec.nat_add.comp
        ((Primrec.nat_mul.comp Primrec.snd Primrec.snd).of_eq fun ⟨_, b⟩ => by simp [sq])
        (Primrec.nat_mul.comp Primrec.snd Primrec.fst))).to_comp
  have hterm1 : Computable fun p : ℕ × ℕ => (p.2 + p.1) ^ (33 * (p.2 ^ 2 + p.2 * p.1)) :=
    primrec_pow.to_comp.comp hbase1 hexp1
  have hexp2 : Computable fun p : ℕ × ℕ => 33 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2 :=
    ((Primrec.nat_mul.comp (Primrec.const 33) Primrec.id).to_comp).comp hEta
  have hterm2 : Computable fun p : ℕ × ℕ =>
      (FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) ^
        (33 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) :=
    primrec_pow.to_comp.comp hEta hexp2
  have h2mu : Computable fun p : ℕ × ℕ => 2 * FlpszInstance.flpszMu p.1 p.2 :=
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp).comp hMu
  have hprod12 : Computable fun p : ℕ × ℕ =>
      (p.2 + p.1) ^ (33 * (p.2 ^ 2 + p.2 * p.1)) *
        (FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) ^
          (33 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hterm1 hterm2
  have hprod123 : Computable fun p : ℕ × ℕ =>
      (p.2 + p.1) ^ (33 * (p.2 ^ 2 + p.2 * p.1)) *
        (FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) ^
          (33 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) *
        (2 * FlpszInstance.flpszMu p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hprod12 h2mu
  have hsum : Computable fun p : ℕ × ℕ =>
      (p.2 + p.1) ^ (33 * (p.2 ^ 2 + p.2 * p.1)) *
        (FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) ^
          (33 * FlpszInstance.flpszEta GraphMinor.GM22.hBound p.1 p.2) *
        (2 * FlpszInstance.flpszMu p.1 p.2) + FlpszInstance.flpszMu p.1 p.2 :=
    Primrec.nat_add.to_comp.comp hprod123 hMu
  exact Primrec.nat_mul.to_comp.comp hLam hsum

theorem computable_preserverTwBound :
    Computable fun x : ℕ × ℕ × ℕ => preserverTwBound x.1 x.2.1 x.2.2 := by
  have hδ : Computable fun x : ℕ × ℕ × ℕ => topoDetailBound x.2.1 x.2.2 :=
    (primrec_topoDetailBound.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to_comp
  have ht : Computable fun x : ℕ × ℕ × ℕ => max 1 (x.2.1 + x.1.choose 2) :=
    (Primrec.nat_max.comp (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (primrec_choose2.comp Primrec.fst))).to_comp
  have hq := computable_flpszQ_GM22.comp (Computable.pair hδ ht)
  have hf_hmid : Computable fun y : ℕ => 2 * (2 * y + 8) :=
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 8))).to_comp
  have hhmid := hf_hmid.comp hq
  have hQ := claim13AHeight_computable.comp (Computable.pair Computable.fst hhmid)
  have hgrid : Computable fun y : ℕ => (2 * y) * (2 * y) :=
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp
  have hpf := computable_planarForcingBound.comp (hgrid.comp hQ)
  have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.1 :=
    (Primrec.fst.comp Primrec.snd).to_comp
  exact (Primrec.nat_add.to_comp.comp hpf hk).of_eq fun ⟨_, _, _⟩ => rfl

end

/-! ## Section 2: Helper lemmas -/

/-- Graph isomorphism preserves `SimpleGraph.IsTree`. -/
private lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  refine ⟨?_, hG.isAcyclic.comap e.symm.toHom e.symm.injective⟩
  have : Nonempty W := hG.connected.nonempty.map e
  refine ⟨fun x y => ?_⟩
  obtain ⟨w⟩ := hG.connected.preconnected (e.symm x) (e.symm y)
  have hwalk : H.Walk (e (e.symm x)) (e (e.symm y)) := w.map e.toHom
  exact ⟨hwalk.copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

/-- Adding `Finset.range k` (`k ≤ H.n`) to every bag of a tree decomposition of
`deleteVertsGraph H (Finset.range k)` yields a tree decomposition of `H` of width `+ k`. -/
private lemma addRangeToTreeDecomp_valid {H : Graph} (hH : H.IsValid) {k w : ℕ} (hk : k ≤ H.n)
    {D : TreeDecomp}
    (hD : D.IsTreeDecomposition (deleteVertsGraph H (Finset.range k)))
    (hw : D.WidthAtMost w) :
    ∃ D' : TreeDecomp, D'.IsTreeDecomposition H ∧ D'.WidthAtMost (w + k) := by
  let D' : TreeDecomp :=
    { bags := D.bags.map (fun b => b ++ List.range k)
      treeEdges := D.treeEdges }
  have hk_eq : D'.k = D.k := by simp [TreeDecomp.k, D']
  have hbag_eq : ∀ t : Fin D'.k, D'.bag t.1 = D.bag t.1 ∪ Finset.range k := by
    intro t
    have htD : t.1 < D.bags.length := by simpa [TreeDecomp.k, D'] using t.2
    simp only [TreeDecomp.bag, D']
    rw [List.getD_eq_getElem _ [] (by simpa [TreeDecomp.k, D'] using t.2), List.getElem_map,
      List.getD_eq_getElem _ [] htD]
    ext v; simp [List.mem_toFinset]
  let eFin : Fin D'.k ≃ Fin D.k := finCongr hk_eq
  let htree_iso : D'.tree ≃g D.tree :=
    { toEquiv := eFin
      map_rel_iff' := by
        intro s t
        change (eFin s ≠ eFin t ∧ ∃ e ∈ D.treeEdges, Joins e (eFin s).1 (eFin t).1) ↔
          (s ≠ t ∧ ∃ e ∈ D.treeEdges, Joins e s.1 t.1)
        simp only [eFin, finCongr_apply, Fin.val_cast, ne_eq, Fin.ext_iff] }
  have hD'_tree : D'.tree.IsTree := isTree_of_iso htree_iso.symm hD.2.2.1
  refine ⟨D', ?_, ?_⟩
  · refine ⟨?_, hD.2.1, hD'_tree, fun h0 => hk_eq.trans (hD.2.2.2.1 h0), ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨h1, h2, h3⟩ := hD.1 e he
      exact ⟨by rw [hk_eq]; exact h1, by rw [hk_eq]; exact h2, h3⟩
    · intro t v hv
      rw [hbag_eq t, Finset.mem_union, Finset.mem_range] at hv
      rcases hv with hvD | hvk
      · exact hD.2.2.2.2.1 (eFin t) v hvD
      · wr_omega
    · intro v hv
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv
      exact ⟨eFin.symm t, by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ ht⟩
    · intro e he
      have ⟨he1, he2⟩ := hH e he
      by_cases heR : e.1 ∈ Finset.range k ∨ e.2 ∈ Finset.range k
      · rcases heR with h1 | h2
        · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.2 he2
          exact ⟨eFin.symm t, by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_right _ h1,
            by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ ht⟩
        · obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 e.1 he1
          exact ⟨eFin.symm t, by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ ht,
            by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_right _ h2⟩
      · push Not at heR
        have he_del : e ∈ (deleteVertsGraph H (Finset.range k)).edges := by
          simp only [deleteVertsGraph, List.mem_filter]
          exact ⟨he, by simp [heR.1, heR.2]⟩
        obtain ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he_del
        exact ⟨eFin.symm t, by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ h1,
          by rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ h2⟩
    · intro v hv
      by_cases hvk : v ∈ Finset.range k
      · have hset : {t : Fin D'.k | v ∈ D'.bag t.1} = Set.univ := by
          ext t; simp [hbag_eq t, hvk]
        rw [hset]
        have hconn : D'.tree.Connected := hD'_tree.connected
        have : Nonempty (Set.univ : Set (Fin D'.k)) :=
          let ⟨t⟩ := hconn.nonempty; ⟨⟨t, trivial⟩⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := hconn.preconnected a.1 b.1
        have hlift : ∀ {x y : Fin D'.k} (wk : D'.tree.Walk x y),
            (D'.tree.induce (Set.univ : Set (Fin D'.k))).Reachable ⟨x, trivial⟩ ⟨y, trivial⟩ := by
          intro x y wk
          induction wk with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih =>
            exact SimpleGraph.Adj.reachable
              (show (D'.tree.induce (Set.univ : Set (Fin D'.k))).Adj ⟨p, trivial⟩ ⟨q, trivial⟩ from hpq)
              |>.trans ih
        exact hlift p
      · have hconnD := hD.2.2.2.2.2.2.2 v hv
        have hmem_back : ∀ t : Fin D.k, v ∈ D.bag t.1 → v ∈ D'.bag (eFin.symm t).1 := fun t ht => by
          rw [hbag_eq (eFin.symm t)]; exact Finset.mem_union_left _ ht
        have : Nonempty {t : Fin D'.k | v ∈ D'.bag t.1} := by
          obtain ⟨⟨t, ht⟩⟩ := hconnD.nonempty
          exact ⟨⟨eFin.symm t, hmem_back t ht⟩⟩
        refine ⟨fun a b => ?_⟩
        have haD : v ∈ D.bag (eFin a.1).1 := by
          have ha : v ∈ D'.bag a.1.1 := a.2
          rw [hbag_eq a.1] at ha
          exact (Finset.mem_union.mp ha).resolve_right hvk
        have hbD : v ∈ D.bag (eFin b.1).1 := by
          have hb : v ∈ D'.bag b.1.1 := b.2
          rw [hbag_eq b.1] at hb
          exact (Finset.mem_union.mp hb).resolve_right hvk
        obtain ⟨p⟩ := hconnD.preconnected ⟨eFin a.1, haD⟩ ⟨eFin b.1, hbD⟩
        have hlift : ∀ {x y : {t : Fin D.k | v ∈ D.bag t.1}}
            (wk : (D.tree.induce {t : Fin D.k | v ∈ D.bag t.1}).Walk x y),
            (D'.tree.induce {t : Fin D'.k | v ∈ D'.bag t.1}).Reachable
              ⟨eFin.symm x.1, hmem_back x.1 x.2⟩
              ⟨eFin.symm y.1, hmem_back y.1 y.2⟩ := by
          intro x y wk
          induction wk with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons s t u hst _ ih =>
            have hst' : D'.tree.Adj (eFin.symm s.1) (eFin.symm t.1) :=
              (htree_iso.map_rel_iff' (a := eFin.symm s.1) (b := eFin.symm t.1)).mp
                (by simpa [htree_iso] using (hst : D.tree.Adj s.1 t.1))
            exact SimpleGraph.Adj.reachable
              (show (D'.tree.induce {t : Fin D'.k | v ∈ D'.bag t.1}).Adj
                ⟨eFin.symm s.1, hmem_back s.1 s.2⟩ ⟨eFin.symm t.1, hmem_back t.1 t.2⟩ from hst')
              |>.trans ih
        have hr := hlift p
        have ha_eq : (⟨eFin.symm (eFin a.1), hmem_back (eFin a.1) haD⟩ : {t : Fin D'.k | v ∈ D'.bag t.1}) = a :=
          Subtype.ext (eFin.symm_apply_apply a.1)
        have hb_eq : (⟨eFin.symm (eFin b.1), hmem_back (eFin b.1) hbD⟩ : {t : Fin D'.k | v ∈ D'.bag t.1}) = b :=
          Subtype.ext (eFin.symm_apply_apply b.1)
        rwa [ha_eq, hb_eq] at hr
  · intro t
    rw [hbag_eq t]
    have hcard := Finset.card_union_le (D.bag t.1) (Finset.range k)
    have hw_t := hw (eFin t)
    rw [Finset.card_range] at hcard
    change (D.bag t.1).card ≤ w + 1 at hw_t
    wr_omega

/-- Deleting edges incident to `W` cannot create a new minor. -/
private lemma hasMinor_of_deleteVertsGraph {K G : Graph} {W : Finset ℕ}
    (hmin : K.HasMinor (deleteVertsGraph G W)) : K.HasMinor G := by
  classical
  have hsub : ∀ e ∈ (deleteVertsGraph G W).edges, e ∈ G.edges := fun e he =>
    (List.mem_filter.mp he).1
  have hadj : ∀ x y, (deleteVertsGraph G W).adj.Adj x y → G.adj.Adj x y :=
    fun x y ⟨hne, e, he, hdir⟩ => ⟨hne, e, hsub e he, hdir⟩
  rcases hmin with ⟨M, hbl, hel, hbd, hconn, hdisj, hedge⟩
  have hmap_e : ∀ j : Fin K.m, ∃ idx : ℕ, ∃ hk : idx < G.m,
      ∃ a ∈ M.branchSet (K.edge j).1, ∃ b ∈ M.branchSet (K.edge j).2,
        Joins (G.edge ⟨idx, hk⟩) a b := by
    intro j
    rcases hedge j with ⟨h1, a, ha, b, hb, hjoins⟩
    obtain ⟨idx, hk, heq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem h1))
    exact ⟨idx, hk, a, ha, b, hb, by change Joins (G.edges[idx]'hk) a b; rw [heq]; exact hjoins⟩
  choose ef hef_lt hef_a hef_ha hef_b hef_hb hef_joins using hmap_e
  let M' : MinorModel := { branch := M.branch, edge := List.ofFn ef }
  refine ⟨M', hbl, by simp [M'], fun x hx v hv => hbd x hx v hv, fun x hx => ?_, hdisj, fun j => ?_⟩
  · have hc := hconn x hx
    have : Nonempty (M'.branchSet x) := hc.nonempty
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hc.preconnected a b
    let emb : (deleteVertsGraph G W).adj.induce (M.branchSet x) →g G.adj.induce (M'.branchSet x) :=
      ⟨id, fun h => hadj _ _ h⟩
    exact ⟨w.map emb⟩
  · have hget : M'.edge.getD j 0 = ef j := by simp [M', List.getD_eq_getElem?_getD, j.2]
    refine ⟨by rw [hget]; exact hef_lt j, hef_a j, hef_ha j, hef_b j, hef_hb j, ?_⟩
    have hedge_eq : G.edge ⟨M'.edge.getD j 0, by rw [hget]; exact hef_lt j⟩ =
        G.edge ⟨ef j, hef_lt j⟩ := congrArg G.edge (Fin.ext hget)
    rw [hedge_eq]; exact hef_joins j

/-- Restrict a `RootedTopoMinor H_top G` whose realization avoids `v` to `G.deleteVerts {v}`. -/
private noncomputable def rootedTopoMinor_deleteVert_of_not_mem_realization
    {H_top G : RootedGraph} (M : RootedTopoMinor H_top G) {v : ℕ}
    (hv_real : v ∉ M.realization.verts) :
    RootedTopoMinor H_top (G.deleteVerts {v}) := by
  classical
  have hphi_ne : ∀ h ∈ H_top.graph.verts, M.phi h ≠ v := fun h hh heq =>
    hv_real (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h, hh, heq⟩))
  have hwalk_av : ∀ u w (hlt : u < w) (hadj : H_top.graph.adj.Adj u w),
      ∀ x ∈ (M.varphi u w hlt hadj).support, x ≠ v := by
    intro u w hlt hadj x hx hxv
    subst hxv
    have hp_mem : (u, w) ∈ H_top.graph.edgePairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (H_top.graph.adj_verts u w hadj), hlt, hadj⟩
    refine hv_real (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, w), hp_mem, ?_⟩))
    rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, hadj⟩), List.mem_toFinset]
    exact hx
  have hlift : ∀ {a b : ℕ} (w : G.graph.adj.Walk a b),
      (∀ x ∈ w.support, x ≠ v) →
      ∃ w' : (G.deleteVerts {v}).graph.adj.Walk a b, w'.support = w.support := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons x y z hxy rest ih =>
      intro hav
      have hx_ne : x ≠ v := hav x (List.mem_cons_self ..)
      have hy_ne : y ≠ v := hav y (List.mem_cons_of_mem x rest.start_mem_support)
      have hxy' : (G.deleteVerts {v}).graph.adj.Adj x y :=
        FinSimpleGraph.deleteVerts_adj_iff.mpr
          ⟨hxy, by simp [hx_ne], by simp [hy_ne]⟩
      obtain ⟨r', hr'⟩ := ih fun q hq => hav q (List.mem_cons_of_mem x hq)
      exact ⟨.cons hxy' r', by simp [hr']⟩
  have hvar_ex : ∀ u w (hlt : u < w) (hadj : H_top.graph.adj.Adj u w),
      ∃ w' : (G.deleteVerts {v}).graph.adj.Walk (M.phi u) (M.phi w),
        w'.support = (M.varphi u w hlt hadj).support :=
    fun u w hlt hadj => hlift (M.varphi u w hlt hadj) (hwalk_av u w hlt hadj)
  exact
    { phi := M.phi
      phi_maps := fun h hh =>
        FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨M.phi_maps h hh, by simp [hphi_ne h hh]⟩
      phi_inj := M.phi_inj
      phi_roots := fun h hh =>
        ⟨Finset.mem_sdiff.mpr ⟨(M.phi_roots h hh).1, by simp [hphi_ne h (H_top.roots_sub hh)]⟩,
          (M.phi_roots h hh).2⟩
      varphi := fun u w hlt hadj => (hvar_ex u w hlt hadj).choose
      varphi_isPath := fun u w hlt hadj => by
        rw [SimpleGraph.Walk.isPath_def, (hvar_ex u w hlt hadj).choose_spec]
        exact (M.varphi_isPath u w hlt hadj).support_nodup
      intern_avoid_branch := fun u w hlt hadj h hh => by
        rw [(hvar_ex u w hlt hadj).choose_spec]
        exact M.intern_avoid_branch u w hlt hadj h hh
      intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x => by
        rw [(hvar_ex u₁ v₁ h1 ha1).choose_spec, (hvar_ex u₂ v₂ h2 ha2).choose_spec]
        exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x }

/-- In ANY normalized `C`-flat decomposition `D'` of `Bstar`:
1. Every `Bstar`-edge with both endpoints in `D'.G0.verts` lies in `D'.plane.adj`.
2. Every distinct pair `u, v ∈ D'.G0.verts` joined by a walk in `Bstar` whose internal vertices
   lie outside `D'.G0.verts` (with at least one internal vertex) satisfies `D'.plane.adj.Adj u v`. -/
private lemma cFlatDecomp_normalized_preserves_edges {Bstar : FinSimpleGraph}
    (D' : CFlatDecomp Bstar) (hnorm : D'.IsNormalized) :
    (∀ u v, Bstar.adj.Adj u v → u ∈ D'.G0.verts → v ∈ D'.G0.verts → D'.plane.adj.Adj u v) ∧
    (∀ u v, u ≠ v → u ∈ D'.G0.verts → v ∈ D'.G0.verts →
      ∀ (w₁ w₂ : ℕ) (hw₁ : w₁ ∈ Bstar.verts \ D'.G0.verts) (hw₂ : w₂ ∈ Bstar.verts \ D'.G0.verts),
      (Bstar.adj.induce ((Bstar.verts \ D'.G0.verts : Finset ℕ) : Set ℕ)).Reachable
        ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ →
      Bstar.adj.Adj u w₁ → Bstar.adj.Adj w₂ v → D'.plane.adj.Adj u v) := by
  constructor
  · intro u v huv hu hv
    rcases D'.edges_cover u v huv with h0 | ⟨F, hF, hFuv⟩
    · exact D'.G0_adj_le_plane h0
    · exfalso
      rcases hnorm.2.1 F hF u v hFuv with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hu
      · exact (Finset.mem_sdiff.mp h2).2 hv
  · intro u v hne hu hv w₁ w₂ hw₁ hw₂ hreach huw₁ hw₂v
    have hw₁_n0 : w₁ ∉ D'.G0.verts := (Finset.mem_sdiff.mp hw₁).2
    have hw₂_n0 : w₂ ∉ D'.G0.verts := (Finset.mem_sdiff.mp hw₂).2
    have hfl_u : ∃ i : Fin D'.flaps.length, D'.flaps[i].adj.Adj u w₁ := by
      rcases D'.edges_cover u w₁ huw₁ with h0 | ⟨F, hF, hFuw⟩
      · exact absurd (D'.G0.adj_verts u w₁ h0).2 hw₁_n0
      · rcases List.mem_iff_getElem.mp hF with ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, hidx⟩, hFuw⟩
    obtain ⟨i, hi_uw₁⟩ := hfl_u
    have hu_F : u ∈ D'.flaps[i].verts := (D'.flaps[i].adj_verts u w₁ hi_uw₁).1
    have hw₁_F : w₁ ∈ D'.flaps[i].verts := (D'.flaps[i].adj_verts u w₁ hi_uw₁).2
    have hstay : ∀ {a b : ((Bstar.verts \ D'.G0.verts : Finset ℕ) : Set ℕ)},
        (Bstar.adj.induce ((Bstar.verts \ D'.G0.verts : Finset ℕ) : Set ℕ)).Reachable a b →
        a.1 ∈ D'.flaps[i].verts → b.1 ∈ D'.flaps[i].verts := by
      intro a b ⟨wk⟩
      induction wk with
      | nil => exact id
      | @cons p q r hpq _ ih =>
        intro hpF
        apply ih
        have hp_n0 : p.1 ∉ D'.G0.verts := (Finset.mem_sdiff.mp p.2).2
        rcases D'.edges_cover p.1 q.1 hpq with h0 | ⟨F', hF', hF'pq⟩
        · exact absurd (D'.G0.adj_verts p.1 q.1 h0).1 hp_n0
        · rcases List.mem_iff_getElem.mp hF' with ⟨j, hj, rfl⟩
          let jf : Fin D'.flaps.length := ⟨j, hj⟩
          by_cases hij : i = jf
          · rw [hij]; exact (D'.flaps[jf].adj_verts p.1 q.1 hF'pq).2
          · exfalso
            have hp_inter : p.1 ∈ D'.flaps[i].verts ∩ D'.flaps[jf].verts :=
              Finset.mem_inter.mpr ⟨hpF, (D'.flaps[jf].adj_verts p.1 q.1 hF'pq).1⟩
            exact hp_n0 (D'.flaps_inter_G0 i jf hij hp_inter)
    have hw₂_F : w₂ ∈ D'.flaps[i].verts := hstay hreach hw₁_F
    have hv_F : v ∈ D'.flaps[i].verts := by
      rcases D'.edges_cover w₂ v hw₂v with h0 | ⟨F', hF', hF'wv⟩
      · exact absurd (D'.G0.adj_verts w₂ v h0).1 hw₂_n0
      · rcases List.mem_iff_getElem.mp hF' with ⟨j, hj, rfl⟩
        let jf : Fin D'.flaps.length := ⟨j, hj⟩
        by_cases hij : i = jf
        · rw [hij]; exact (D'.flaps[jf].adj_verts w₂ v hF'wv).2
        · exfalso
          have hw₂_inter : w₂ ∈ D'.flaps[i].verts ∩ D'.flaps[jf].verts :=
            Finset.mem_inter.mpr ⟨hw₂_F, (D'.flaps[jf].adj_verts w₂ v hF'wv).1⟩
          exact hw₂_n0 (D'.flaps_inter_G0 i jf hij hw₂_inter)
    let F := D'.flaps[i]
    have hF_mem : F ∈ D'.flaps := List.getElem_mem i.2
    have hu_P : u ∈ F.verts ∩ D'.G0.verts := Finset.mem_inter.mpr ⟨hu_F, hu⟩
    have hv_P : v ∈ F.verts ∩ D'.G0.verts := Finset.mem_inter.mpr ⟨hv_F, hv⟩
    have hsub2 : ({u, v} : Finset ℕ) ⊆ F.verts ∩ D'.G0.verts := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_P
      · exact (Finset.mem_singleton.mp hx') ▸ hv_P
    have hcard_le := D'.flap_attach_card F hF_mem
    have hcard_ge : 2 ≤ (F.verts ∩ D'.G0.verts).card := by
      calc 2 = ({u, v} : Finset ℕ).card := (Finset.card_pair hne).symm
        _ ≤ (F.verts ∩ D'.G0.verts).card := Finset.card_le_card hsub2
    by_cases hcard2 : (F.verts ∩ D'.G0.verts).card = 2
    · have heq : F.verts ∩ D'.G0.verts = {u, v} :=
        (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne, hcard2])).symm
      exact D'.flap_attach_two F hF_mem u v heq hne
    · have hcard3 : (F.verts ∩ D'.G0.verts).card = 3 := by wr_omega
      have hne_sd : ((F.verts ∩ D'.G0.verts) \ {u, v}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub' : F.verts ∩ D'.G0.verts ⊆ {u, v} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_pair hne] at hle; wr_omega
      obtain ⟨w, hw_sd⟩ := hne_sd
      obtain ⟨hw_P, hw_not⟩ := Finset.mem_sdiff.mp hw_sd
      have hwu : u ≠ w := fun h => hw_not (by simp [h])
      have hwv : v ≠ w := fun h => hw_not (by simp [h])
      have hsub3 : ({u, v, w} : Finset ℕ) ⊆ F.verts ∩ D'.G0.verts := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hu_P
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hv_P
          · exact (Finset.mem_singleton.mp hx2) ▸ hw_P
      have hcard3_lhs : ({u, v, w} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hwu]), Finset.card_pair hwv]
      have heq3 : F.verts ∩ D'.G0.verts = {u, v, w} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by rw [hcard3_lhs, hcard3])).symm
      exact (D'.plane.hasFiniteTriangleFace_adj
        (D'.flap_attach_three F hF_mem u v w heq3 hne hwu hwv)).1

/-- Every vertex of a wall `W` of height and width at least `2` has an incident edge in `G`. -/
private lemma wall_verts_has_adj {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r)
    (W : Wall G h r) {x : ℕ} (hx : x ∈ W.verts) :
    ∃ y, G.adj.Adj x y := by
  have helem_has_nbr : ∀ u ∈ elemWallVerts h r, ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj u v := by
    intro u hu
    obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hu
    have hstep_right : j + 1 < 2 * r → isElemWallCorner h r i (j + 1) = false →
        ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj (gridVertex (2 * r) i j) v := fun hj1 hc1 =>
      ⟨gridVertex (2 * r) i (j + 1), gridVertex_mem_elemWallVerts hi hj1 hc1,
        ⟨i, j, i, j + 1, rfl, rfl, hi, hj, hi, hj1, hc, hc1, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    have hstep_left : 0 < j → isElemWallCorner h r i (j - 1) = false →
        ∃ v ∈ elemWallVerts h r, (elemWallAdj h r).Adj (gridVertex (2 * r) i j) v := fun hj0 hc0 =>
      ⟨gridVertex (2 * r) i (j - 1), gridVertex_mem_elemWallVerts hi (by wr_omega) hc0,
        ⟨i, j, i, j - 1, rfl, rfl, hi, hj, hi, by wr_omega, hc, hc0, Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩
    by_cases hj1 : j + 1 < 2 * r ∧ isElemWallCorner h r i (j + 1) = false
    · exact hstep_right hj1.1 hj1.2
    · have hj0 : 0 < j ∧ isElemWallCorner h r i (j - 1) = false := by
        rw [isElemWallCorner_eq_false_iff] at hc ⊢
        by_cases hpar : h % 2 = 0
        · simp only [hpar, ↓reduceIte] at hc ⊢
          by_cases hj_next : j + 1 < 2 * r
          · have hcorn : isElemWallCorner h r i (j + 1) = true := by
              cases h : isElemWallCorner h r i (j + 1)
              · exact (hj1 ⟨hj_next, h⟩).elim
              · rfl
            have hnotf : ¬ isElemWallCorner h r i (j + 1) = false := by rw [hcorn]; simp
            rw [isElemWallCorner_eq_false_iff] at hnotf
            simp only [hpar, ↓reduceIte] at hnotf
            wr_omega
          · wr_omega
        · simp only [hpar, ↓reduceIte] at hc ⊢
          by_cases hj_next : j + 1 < 2 * r
          · have hcorn : isElemWallCorner h r i (j + 1) = true := by
              cases h : isElemWallCorner h r i (j + 1)
              · exact (hj1 ⟨hj_next, h⟩).elim
              · rfl
            have hnotf : ¬ isElemWallCorner h r i (j + 1) = false := by rw [hcorn]; simp
            rw [isElemWallCorner_eq_false_iff] at hnotf
            simp only [hpar, ↓reduceIte] at hnotf
            wr_omega
          · wr_omega
      exact hstep_left hj0.1 hj0.2
  have hpath_adj : ∀ {P : Path} (hP : P.IsPathIn G {v | v < G.n} {e | e < G.m}),
      2 ≤ P.verts.length → ∀ z ∈ P.verts, ∃ y, G.adj.Adj z y := by
    intro P hP hlen2 z hz
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
    have hP_el : P.edges.length + 1 = P.verts.length := hP.2.2.1
    by_cases hi1 : idx < P.edges.length
    · obtain ⟨hlt, _, hj⟩ := hP.2.2.2.2 ⟨idx, hi1⟩
      have hne : P.verts[idx]'hidx ≠ P.verts[idx + 1]'(by wr_omega) := fun heq =>
        by have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      have hj' : Joins (G.edge ⟨P.edges[idx]'hi1, hlt⟩) (P.verts[idx]'hidx) (P.verts[idx + 1]'(by wr_omega)) := by
        rw [List.getD_eq_getElem _ 0 hidx, List.getD_eq_getElem _ 0 (show idx + 1 < P.verts.length by wr_omega)] at hj
        exact hj
      exact ⟨P.verts[idx + 1]'(by wr_omega), hne, G.edge ⟨P.edges[idx]'hi1, hlt⟩, List.getElem_mem hlt, hj'⟩
    · have hi0 : idx - 1 < P.edges.length := by wr_omega
      obtain ⟨hlt, _, hj⟩ := hP.2.2.2.2 ⟨idx - 1, hi0⟩
      have hne : P.verts[idx]'hidx ≠ P.verts[idx - 1]'(by wr_omega) := fun heq =>
        by have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq; wr_omega
      have hj' : Joins (G.edge ⟨P.edges[idx - 1]'hi0, hlt⟩) (P.verts[idx - 1]'(by wr_omega)) (P.verts[idx]'hidx) := by
        have hstep : idx - 1 + 1 = idx := by wr_omega
        rw [List.getD_eq_getElem _ 0 (show idx - 1 < P.verts.length by wr_omega),
          List.getD_eq_getElem _ 0 (show idx - 1 + 1 < P.verts.length by wr_omega)] at hj
        simpa [hstep] using hj
      exact ⟨P.verts[idx - 1]'(by wr_omega), hne, G.edge ⟨P.edges[idx - 1]'hi0, hlt⟩, List.getElem_mem hlt, hj'.symm⟩
  have hedge_len2 : ∀ {u v : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
      (hadj : (elemWallAdj h r).Adj u v), 2 ≤ (W.subdiv.edgePath s(u, v)).verts.length := by
    intro u v hu hv hadj
    obtain ⟨hP, hends⟩ := W.subdiv.edgePath_valid u hu v hv hadj
    have hne_uv : W.subdiv.vertMap u ≠ W.subdiv.vertMap v := fun heq =>
      hadj.ne (W.subdiv.vertMap_inj u hu v hv heq)
    cases hvs : (W.subdiv.edgePath s(u, v)).verts with
    | nil => exact absurd hvs hP.1
    | cons a l =>
      cases l with
      | nil =>
        exfalso
        have hf : (W.subdiv.edgePath s(u, v)).first = a := by simp [Path.first, hvs]
        have hl : (W.subdiv.edgePath s(u, v)).last = a := by simp [Path.last, hvs]
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne_uv (h1.symm.trans (hf.trans (hl.symm.trans h2)))
        · exact hne_uv (h2.symm.trans (hl.trans (hf.symm.trans h1)))
      | cons b bs => simp
  rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, v, hv, hadj, hmem⟩
  · obtain ⟨v, hv, hadj⟩ := helem_has_nbr u hu
    obtain ⟨hP, hends⟩ := W.subdiv.edgePath_valid u hu v hv hadj
    have hu_mem : W.subdiv.vertMap u ∈ (W.subdiv.edgePath s(u, v)).verts := by
      cases hvs : (W.subdiv.edgePath s(u, v)).verts with
      | nil => exact absurd hvs hP.1
      | cons a l =>
        rcases hends with ⟨hf, _⟩ | ⟨_, hl⟩
        · rw [← hf]; simp [Path.first, hvs]
        · rw [← hl]
          have : (W.subdiv.edgePath s(u, v)).last = (a :: l).getLast (List.cons_ne_nil a l) := by
            simp [Path.last, hvs, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]
          rw [this]; exact List.getLast_mem (List.cons_ne_nil a l)
    exact hpath_adj hP (hedge_len2 hu hv hadj) _ hu_mem
  · exact hpath_adj (W.subdiv.edgePath_valid u hu v hv hadj).1 (hedge_len2 hu hv hadj) x hmem

/-! ## Section 3: Workspace construction on a normalized `C`-flat plane graph -/

/-- Given a `(2q + 8) × (2q + 8)` `GridPartition` `GP` on `Γ_mid` with separating cycle `C_B` on
`rectPerim 1 (2q + 6) 1 (2q + 6)` and a target `PlaneGraph` `Γ_tgt` (here `I.D.plane`) whose outer
cycle `C_tgt` realizes `C_B`, whose vertices are `Γ_mid.InClosedInner C_B`, and which preserves all
edges of `C_tgt` and all `Γ_mid`-edges touching `InStrictInner C_B`, construct a `2q`-workspace on
`Γ_tgt`. -/
private theorem build_workspace_from_rectCycle
    {Γ_mid Γ_tgt : PlaneGraph} {q : ℕ} (hq : 1 ≤ q)
    (GP : GridPartition Γ_mid (2 * q + 8) (2 * q + 8))
    (hGP_cov : ∀ v ∈ Γ_mid.verts, ∃ r c : Fin (2 * q + 8), v ∈ GP.cell r c)
    (C_B : List (Fin Γ_mid.map.F)) (hC_B_real : Γ_mid.IsRealCycle C_B)
    (hv_cyc_ex : ∃ v ∈ GP.cell ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩, Γ_mid.OnCycleVert C_B v)
    (hC_B_in : ∀ r c : Fin (2 * q + 8), 1 < r.1 → r.1 < 2 * q + 6 → 1 < c.1 → c.1 < 2 * q + 6 →
      ∀ v ∈ GP.cell r c, Γ_mid.InStrictInner C_B v)
    (hC_B_out : ∀ r c : Fin (2 * q + 8), (r.1 < 1 ∨ 2 * q + 6 < r.1 ∨ c.1 < 1 ∨ 2 * q + 6 < c.1) →
      ∀ v ∈ GP.cell r c, ¬ Γ_mid.InClosedInner C_B v)
    (C_tgt : List (Fin Γ_tgt.map.F))
    (hC_tgt_bounds : Γ_tgt.BoundsOuterFace C_tgt)
    (hC_tgt_edges : ∀ c ∈ C_tgt, ∃ u v,
      Γ_tgt.map.lab c = some u ∧ Γ_tgt.map.lab (Γ_tgt.map.t0 c) = some v ∧ Γ_tgt.adj.Adj u v)
    (hV_eq : ∀ v, v ∈ Γ_tgt.verts ↔ Γ_mid.InClosedInner C_B v)
    (hOnC_iff : ∀ v, Γ_tgt.OnCycleVert C_tgt v ↔ Γ_mid.OnCycleVert C_B v)
    (hOut_iff : ∀ v, Γ_tgt.OnOuterFace v ↔ Γ_mid.OnCycleVert C_B v)
    (hEdge_pres : ∀ u v, Γ_mid.adj.Adj u v →
      (Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v) → Γ_tgt.adj.Adj u v) :
    Nonempty (Workspace Γ_tgt (2 * q)) := by
  classical
  let M : ℕ := 2 * q + 4
  obtain ⟨v_cyc, hv_cyc_cell, hv_cyc_onC⟩ := hv_cyc_ex
  obtain ⟨u₂, hu₂_cell, u₁, hu₁_cell, hu21_adj⟩ :=
    GP.cell_adj (⟨2, by wr_omega⟩, ⟨2, by wr_omega⟩) (⟨1, by wr_omega⟩, ⟨2, by wr_omega⟩)
      (show ((2 : ℤ) - 1).natAbs + ((2 : ℤ) - 2).natAbs = 1 by rfl)
  obtain ⟨w12, hw12_supp⟩ := GP.cell_conn ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩ u₁ hu₁_cell v_cyc hv_cyc_cell
  have hpref_ex : ∀ {s t : ℕ} (wk : Γ_mid.adj.Walk s t),
      (∀ x ∈ wk.support, x ∈ GP.cell ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩) →
      Γ_mid.OnCycleVert C_B t →
      (¬ Γ_mid.OnCycleVert C_B s → Γ_mid.InStrictInner C_B s) →
      ∃ (v_hit : ℕ) (wp : Γ_mid.adj.Walk s v_hit),
        Γ_mid.OnCycleVert C_B v_hit ∧
        (∀ x ∈ wp.support, x ∈ GP.cell ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩) ∧
        (∀ x ∈ wp.support.dropLast, Γ_mid.InStrictInner C_B x) := by
    intro s t wk
    induction wk with
    | @nil u =>
      intro hsp ht _
      exact ⟨u, .nil, ht, hsp, by simp⟩
    | @cons a b c hab rest ih =>
      intro hsp hc ha_in
      by_cases haC : Γ_mid.OnCycleVert C_B a
      · exact ⟨a, .nil, haC, fun x hx => by simp at hx; exact hx ▸ hsp a (List.mem_cons_self ..), by simp⟩
      · have ha_str : Γ_mid.InStrictInner C_B a := ha_in haC
        have hb_in : ¬ Γ_mid.OnCycleVert C_B b → Γ_mid.InStrictInner C_B b := fun hbC =>
          (Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 ha_str hab).resolve_left hbC
        obtain ⟨vh, wp, hvhC, hwp_c, hwp_dl⟩ := ih (fun x hx => hsp x (List.mem_cons_of_mem a hx)) hc hb_in
        refine ⟨vh, .cons hab wp, hvhC, ?_, ?_⟩
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hsp x (List.mem_cons_self ..)
          · exact hwp_c x hx'
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil wp),
            List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ha_str
          · exact hwp_dl x hx'
  have hu₂_str : Γ_mid.InStrictInner C_B u₂ :=
    hC_B_in ⟨2, by wr_omega⟩ ⟨2, by wr_omega⟩ (by dsimp; wr_omega) (by dsimp; wr_omega)
      (by dsimp; wr_omega) (by dsimp; wr_omega) u₂ hu₂_cell
  have hu₁_in : ¬ Γ_mid.OnCycleVert C_B u₁ → Γ_mid.InStrictInner C_B u₁ := fun h =>
    (Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hu₂_str hu21_adj).resolve_left h
  obtain ⟨v_hit, wp, hv_hit_onC, hwp_cell, hwp_dl⟩ := hpref_ex w12 hw12_supp hv_cyc_onC hu₁_in
  have hwp_lift : ∀ {a b : ℕ} (w : Γ_mid.adj.Walk a b),
      (∀ x ∈ w.support.dropLast, Γ_mid.InStrictInner C_B x) →
      ∃ w' : Γ_tgt.adj.Walk a b, w'.support = w.support := by
    intro a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons x y z hxy rest ih =>
      intro hdl
      have hx_str : Γ_mid.InStrictInner C_B x := by
        apply hdl x
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)]
        exact List.mem_cons_self ..
      have hxy' : Γ_tgt.adj.Adj x y := hEdge_pres x y hxy (Or.inl hx_str)
      obtain ⟨r', hr'⟩ := ih fun p hp => hdl p (by
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil rest)]
        exact List.mem_cons_of_mem x hp)
      exact ⟨.cons hxy' r', by simp [hr']⟩
  obtain ⟨wp_D, hwp_D_sp⟩ := hwp_lift wp hwp_dl
  have hu21_D : Γ_tgt.adj.Adj u₂ u₁ := hEdge_pres u₂ u₁ hu21_adj (Or.inl hu₂_str)
  let P_tail : Finset ℕ := wp.support.toFinset
  have hP_tail_sub_12 : P_tail ⊆ GP.cell ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩ := fun x hx =>
    hwp_cell x (List.mem_toFinset.mp hx)
  have hP_tail_sub_D : P_tail ⊆ Γ_tgt.verts := by
    intro x hx
    rw [hV_eq]
    have hx_sp := List.mem_toFinset.mp hx
    by_cases hxe : x = v_hit
    · exact Or.inl (hxe ▸ hv_hit_onC)
    · have hx_dl : x ∈ wp.support.dropLast := by
        have hsplit := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil wp)
        have hlast : wp.support.getLast (SimpleGraph.Walk.support_ne_nil wp) = v_hit :=
          SimpleGraph.Walk.getLast_support wp
        rw [← hsplit, hlast, List.mem_append, List.mem_singleton] at hx_sp
        exact hx_sp.resolve_right hxe
      exact Or.inr (hwp_dl x hx_dl)
  let cell₀ : Fin M → Fin M → Finset ℕ := fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then GP.cell ⟨2, by wr_omega⟩ ⟨2, by wr_omega⟩ ∪ P_tail
    else GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩
  have hinner_str : ∀ i j : Fin M, ∀ x ∈ GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩,
      Γ_mid.InStrictInner C_B x := fun i j x hx =>
    hC_B_in ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ (by dsimp; wr_omega) (by dsimp; wr_omega)
      (by dsimp; wr_omega) (by dsimp; wr_omega) x hx
  have hcell₀_sub : ∀ i j : Fin M, cell₀ i j ⊆ Γ_tgt.verts := fun i j x hx => by
    dsimp only [cell₀] at hx
    split_ifs at hx
    · rcases Finset.mem_union.mp hx with h1 | h2
      · rw [hV_eq]; exact Or.inr (hinner_str ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ x h1)
      · exact hP_tail_sub_D h2
    · rw [hV_eq]; exact Or.inr (hinner_str i j x hx)
  have hcell₀_ne : ∀ i j : Fin M, (cell₀ i j).Nonempty := fun i j => by
    dsimp only [cell₀]; split_ifs
    · exact (GP.cell_nonempty ⟨2, by wr_omega⟩ ⟨2, by wr_omega⟩).mono Finset.subset_union_left
    · exact GP.cell_nonempty ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩
  have hcell₀_disj : ∀ i₁ j₁ i₂ j₂ : Fin M, (i₁, j₁) ≠ (i₂, j₂) →
      Disjoint (cell₀ i₁ j₁) (cell₀ i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hne
    have hdisj_GP : ∀ (a₁ b₁ a₂ b₂ : Fin (2 * q + 8)), (a₁.1, b₁.1) ≠ (a₂.1, b₂.1) →
        Disjoint (GP.cell a₁ b₁) (GP.cell a₂ b₂) := fun a₁ b₁ a₂ b₂ h =>
      GP.cell_disj a₁ b₁ a₂ b₂ (fun heq => h (Prod.ext
        (congrArg (fun p => p.1.1) heq) (congrArg (fun p => p.2.1) heq)))
    dsimp only [cell₀]
    split_ifs with h1 h2 h2
    · exact (hne (Prod.ext (Fin.ext (by dsimp only; wr_omega)) (Fin.ext (by dsimp only; wr_omega)))).elim
    · exact Finset.disjoint_union_left.mpr
        ⟨hdisj_GP _ _ _ _ (by
            intro h; apply hne
            have hf : 2 = i₂.1 + 2 := congrArg Prod.fst h
            have hs : 2 = j₂.1 + 2 := congrArg Prod.snd h
            exact Prod.ext (Fin.ext (by dsimp only; wr_omega)) (Fin.ext (by dsimp only; wr_omega))),
         Disjoint.mono_left hP_tail_sub_12 (hdisj_GP _ _ _ _ (by
            intro h; have hf : 1 = i₂.1 + 2 := congrArg Prod.fst h; wr_omega))⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisj_GP _ _ _ _ (by
            intro h; apply hne
            have hf : i₁.1 + 2 = 2 := congrArg Prod.fst h
            have hs : j₁.1 + 2 = 2 := congrArg Prod.snd h
            exact Prod.ext (Fin.ext (by dsimp only; wr_omega)) (Fin.ext (by dsimp only; wr_omega))),
         Disjoint.mono_right hP_tail_sub_12 (hdisj_GP _ _ _ _ (by
            intro h; have hf : i₁.1 + 2 = 1 := congrArg Prod.fst h; wr_omega))⟩
    · exact hdisj_GP _ _ _ _ (by
        intro h; apply hne
        have hf : i₁.1 + 2 = i₂.1 + 2 := congrArg Prod.fst h
        have hs : j₁.1 + 2 = j₂.1 + 2 := congrArg Prod.snd h
        exact Prod.ext (Fin.ext (by dsimp only; wr_omega)) (Fin.ext (by dsimp only; wr_omega)))
  have hcell_lift : ∀ (i j : Fin M) (u v : ℕ),
      u ∈ GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ →
      v ∈ GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ →
      ∃ w : Γ_tgt.adj.Walk u v,
        ∀ x ∈ w.support, x ∈ GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ := by
    intro i j u v hu hv
    obtain ⟨w, hw⟩ := GP.cell_conn ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩ u hu v hv
    have hrec : ∀ {a b : ℕ} (wk : Γ_mid.adj.Walk a b),
        (∀ x ∈ wk.support, x ∈ GP.cell ⟨i.1 + 2, by wr_omega⟩ ⟨j.1 + 2, by wr_omega⟩) →
        ∃ wk' : Γ_tgt.adj.Walk a b, wk'.support = wk.support := by
      intro a b wk
      induction wk with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons p q' r hpq rest ih =>
        intro hsp
        have hp_str := hinner_str i j p (hsp p (List.mem_cons_self ..))
        obtain ⟨r', hr'⟩ := ih fun x hx => hsp x (List.mem_cons_of_mem p hx)
        exact ⟨.cons (hEdge_pres p q' hpq (Or.inl hp_str)) r', by simp [hr']⟩
    obtain ⟨w', hw'⟩ := hrec w hw
    exact ⟨w', fun x hx => hw x (hw' ▸ hx)⟩
  have hcell₀_conn : ∀ i j : Fin M, ∀ u ∈ cell₀ i j, ∀ v ∈ cell₀ i j,
      ∃ w : Γ_tgt.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell₀ i j := by
    intro i j u hu v hv
    dsimp only [cell₀] at hu hv ⊢
    split_ifs at hu hv ⊢ with h00
    · have hto_u2 : ∀ z ∈ GP.cell ⟨2, by wr_omega⟩ ⟨2, by wr_omega⟩ ∪ P_tail,
          ∃ w : Γ_tgt.adj.Walk z u₂, ∀ x ∈ w.support,
            x ∈ GP.cell ⟨2, by wr_omega⟩ ⟨2, by wr_omega⟩ ∪ P_tail := by
        intro z hz
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨w, hw⟩ := hcell_lift ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ z u₂ h1 hu₂_cell
          exact ⟨w, fun x hx => Finset.mem_union_left _ (hw x hx)⟩
        · have hz_sp : z ∈ wp_D.support := hwp_D_sp.symm ▸ List.mem_toFinset.mp h2
          let w_to_u1 : Γ_tgt.adj.Walk z u₁ := (wp_D.takeUntil z hz_sp).reverse
          refine ⟨w_to_u1.concat hu21_D.symm, fun x hx => ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx1 | rfl
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
            have hx_wp := SimpleGraph.Walk.support_takeUntil_subset_support wp_D hz_sp hx1
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hwp_D_sp ▸ hx_wp))
          · exact Finset.mem_union_left _ hu₂_cell
      obtain ⟨wu, hwu⟩ := hto_u2 u hu
      obtain ⟨wv, hwv⟩ := hto_u2 v hv
      refine ⟨wu.append wv.reverse, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hwu x h1
      · rw [SimpleGraph.Walk.support_reverse] at h2
        exact hwv x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
    · exact hcell_lift i j u v hu hv
  have hcell₀_adj : ∀ p₁ p₂ : Fin M × Fin M, CellGridAdj p₁ p₂ →
      ∃ u ∈ cell₀ p₁.1 p₁.2, ∃ v ∈ cell₀ p₂.1 p₂.2, Γ_tgt.adj.Adj u v := by
    intro p₁ p₂ hga
    have h1 := p₁.1.2; have h2 := p₁.2.2; have h3 := p₂.1.2; have h4 := p₂.2.2
    dsimp only [M] at h1 h2 h3 h4
    let q₁ : Fin (2 * q + 8) × Fin (2 * q + 8) := (⟨p₁.1.1 + 2, by wr_omega⟩, ⟨p₁.2.1 + 2, by wr_omega⟩)
    let q₂ : Fin (2 * q + 8) × Fin (2 * q + 8) := (⟨p₂.1.1 + 2, by wr_omega⟩, ⟨p₂.2.1 + 2, by wr_omega⟩)
    have hga' : CellGridAdj q₁ q₂ := by
      unfold CellGridAdj at hga ⊢; dsimp only [q₁, q₂]; wr_omega
    obtain ⟨u, hu, v, hv, huv⟩ := GP.cell_adj q₁ q₂ hga'
    have hu_in : u ∈ cell₀ p₁.1 p₁.2 := by
      dsimp only [cell₀]; split_ifs with h
      · exact Finset.mem_union_left _ (by
          rcases h with ⟨h1, h2⟩
          have hr : q₁.1 = ⟨2, by wr_omega⟩ := Fin.ext (by dsimp [q₁]; wr_omega)
          have hc : q₁.2 = ⟨2, by wr_omega⟩ := Fin.ext (by dsimp [q₁]; wr_omega)
          rw [hr, hc] at hu; exact hu)
      · exact hu
    have hv_in : v ∈ cell₀ p₂.1 p₂.2 := by
      dsimp only [cell₀]; split_ifs with h
      · exact Finset.mem_union_left _ (by
          rcases h with ⟨h1, h2⟩
          have hr : q₂.1 = ⟨2, by wr_omega⟩ := Fin.ext (by dsimp [q₂]; wr_omega)
          have hc : q₂.2 = ⟨2, by wr_omega⟩ := Fin.ext (by dsimp [q₂]; wr_omega)
          rw [hr, hc] at hv; exact hv)
      · exact hv
    exact ⟨u, hu_in, v, hv_in, hEdge_pres u v huv (Or.inl (hinner_str p₁.1 p₁.2 u hu))⟩
  have hv_hit_mem : v_hit ∈ cell₀ ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ := by
    dsimp only [cell₀]; simp only [and_self, ↓reduceIte]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support wp))
  have hcell₀_outer : ∃ v ∈ cell₀ ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩, Γ_tgt.OnOuterFace v :=
    ⟨v_hit, hv_hit_mem, (hOut_iff v_hit).mpr hv_hit_onC⟩
  have hcell₀_reach : ∀ v ∈ Γ_tgt.verts,
      ∃ i j : Fin M, ∃ u ∈ cell₀ i j, Γ_tgt.adj.Reachable v u := by
    have hcyc_reach : ∀ x y, Γ_tgt.OnCycleVert C_tgt x →
        Γ_tgt.OnCycleVert C_tgt y → Γ_tgt.adj.Reachable x y := by
      have hC_step : ∀ (i : ℕ) (hi : i < C_tgt.length),
          ∀ u v, Γ_tgt.map.lab (C_tgt[i]'hi) = some u →
          Γ_tgt.map.lab (C_tgt[(i + 1) % C_tgt.length]'(Nat.mod_lt _ hC_tgt_bounds.1.1.1)) = some v →
          Γ_tgt.adj.Adj u v := by
        intro i hi u v hu hv
        obtain ⟨u', v', hu', hv', h_uv⟩ := hC_tgt_edges _ (List.getElem_mem hi)
        have hu_eq : u = u' := Option.some.inj (hu.symm.trans hu')
        have hv_eq : v = v' := Option.some.inj
          ((hv.symm.trans (NodeMap.IsValid.lab_eq_of_sameVertex Γ_tgt.map_valid.1
            (hC_tgt_bounds.1.1.2.2.2 ⟨i, hi⟩).symm)).trans hv')
        exact hu_eq ▸ hv_eq ▸ h_uv
      have hto0 : ∀ (i : ℕ) (hi : i < C_tgt.length) (x : ℕ),
          Γ_tgt.map.lab (C_tgt[i]'hi) = some x →
          ∀ (x₀ : ℕ), Γ_tgt.map.lab (C_tgt[0]'hC_tgt_bounds.1.1.1) = some x₀ →
          Γ_tgt.adj.Reachable x₀ x := by
        intro i
        induction i with
        | zero => intro _ x hx x₀ hx₀; rw [Option.some.inj (hx₀.symm.trans hx)]
        | succ m ih =>
          intro hm x hx x₀ hx₀
          have hm' : m < C_tgt.length := by wr_omega
          have hreal := hC_tgt_bounds.1.2 _ (List.getElem_mem hm')
          obtain ⟨xm, hxm⟩ := Option.ne_none_iff_exists'.mp (Γ_tgt.map_valid.2.2.1 _ hreal).1
          have hmod : (m + 1) % C_tgt.length = m + 1 := Nat.mod_eq_of_lt hm
          have hadj : Γ_tgt.adj.Adj xm x :=
            hC_step m hm' xm x hxm (by simpa [hmod] using hx)
          exact (ih hm' xm hxm x₀ hx₀).trans hadj.reachable
      intro x y ⟨cx, hcx, hlabx⟩ ⟨cy, hcy, hlaby⟩
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hcx
      obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hcy
      have hreal0 := hC_tgt_bounds.1.2 _ (List.getElem_mem hC_tgt_bounds.1.1.1)
      obtain ⟨x₀, hx₀⟩ := Option.ne_none_iff_exists'.mp (Γ_tgt.map_valid.2.2.1 _ hreal0).1
      exact (hto0 ix hix x hlabx x₀ hx₀).symm.trans (hto0 iy hiy y hlaby x₀ hx₀)
    -- Pick any vertex `v_out` in `GP.cell 0 0` (guaranteed `¬ Γ_mid.InClosedInner C_B v_out`).
    obtain ⟨v_out, hv_out_cell⟩ := GP.cell_nonempty ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩
    have hv_out_notIn : ¬ Γ_mid.InClosedInner C_B v_out :=
      hC_B_out ⟨0, by wr_omega⟩ ⟨0, by wr_omega⟩ (Or.inl (by dsimp; wr_omega)) v_out hv_out_cell
    have hGP_reach : ∀ v ∈ Γ_mid.verts, Γ_mid.adj.Reachable v v_out := by
      intro v hv
      obtain ⟨rv, cv, hv_c⟩ := hGP_cov v hv
      have hstep_cell : ∀ (p₁ p₂ : Fin (2 * q + 8) × Fin (2 * q + 8)), CellGridAdj p₁ p₂ →
          ∀ x ∈ GP.cell p₁.1 p₁.2, ∀ y ∈ GP.cell p₂.1 p₂.2, Γ_mid.adj.Reachable x y := by
        intro p₁ p₂ hga x hx y hy
        obtain ⟨a, ha, b, hb, hab⟩ := GP.cell_adj p₁ p₂ hga
        obtain ⟨wx, _⟩ := GP.cell_conn p₁.1 p₁.2 x hx a ha
        obtain ⟨wy, _⟩ := GP.cell_conn p₂.1 p₂.2 b hb y hy
        exact ⟨(wx.append (.cons hab .nil)).append wy⟩
      have hrow : ∀ (r : Fin (2 * q + 8)) (c₁ c₂ : Fin (2 * q + 8)),
          ∀ x ∈ GP.cell r c₁, ∀ y ∈ GP.cell r c₂, Γ_mid.adj.Reachable x y := by
        intro r c₁ c₂
        suffices h : ∀ d (a b : Fin (2 * q + 8)), (a.1 - b.1 : ℤ).natAbs ≤ d →
            ∀ x ∈ GP.cell r a, ∀ y ∈ GP.cell r b, Γ_mid.adj.Reachable x y from
          h (2 * q + 8) c₁ c₂ (by wr_omega)
        intro d; induction d with
        | zero =>
          intro a b hle x hx y hy
          have hab : a = b := Fin.ext (by wr_omega)
          subst hab; obtain ⟨w, _⟩ := GP.cell_conn r a x hx y hy; exact ⟨w⟩
        | succ d ih =>
          intro a b hle x hx y hy
          by_cases hab : a = b
          · subst hab; obtain ⟨w, _⟩ := GP.cell_conn r a x hx y hy; exact ⟨w⟩
          · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            have ha2 := a.2; have hb2 := b.2
            let a' : Fin (2 * q + 8) := if hlt : a.1 < b.1 then ⟨a.1 + 1, by wr_omega⟩ else ⟨a.1 - 1, by wr_omega⟩
            obtain ⟨z, hz⟩ := GP.cell_nonempty r a'
            have hga : CellGridAdj (r, a) (r, a') := by
              unfold CellGridAdj; dsimp only [a']; split_ifs with hlt <;> dsimp only <;> wr_omega
            have hle' : (a'.1 - b.1 : ℤ).natAbs ≤ d := by
              dsimp only [a']; split_ifs with hlt <;> dsimp only <;> wr_omega
            exact (hstep_cell (r, a) (r, a') hga x hx z hz).trans (ih a' b hle' z hz y hy)
      have hcol : ∀ (c : Fin (2 * q + 8)) (r₁' r₂' : Fin (2 * q + 8)),
          ∀ x ∈ GP.cell r₁' c, ∀ y ∈ GP.cell r₂' c, Γ_mid.adj.Reachable x y := by
        intro c r₁' r₂'
        suffices h : ∀ d (a b : Fin (2 * q + 8)), (a.1 - b.1 : ℤ).natAbs ≤ d →
            ∀ x ∈ GP.cell a c, ∀ y ∈ GP.cell b c, Γ_mid.adj.Reachable x y from
          h (2 * q + 8) r₁' r₂' (by wr_omega)
        intro d; induction d with
        | zero =>
          intro a b hle x hx y hy
          have hab : a = b := Fin.ext (by wr_omega)
          subst hab; obtain ⟨w, _⟩ := GP.cell_conn a c x hx y hy; exact ⟨w⟩
        | succ d ih =>
          intro a b hle x hx y hy
          by_cases hab : a = b
          · subst hab; obtain ⟨w, _⟩ := GP.cell_conn a c x hx y hy; exact ⟨w⟩
          · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            have ha2 := a.2; have hb2 := b.2
            let a' : Fin (2 * q + 8) := if hlt : a.1 < b.1 then ⟨a.1 + 1, by wr_omega⟩ else ⟨a.1 - 1, by wr_omega⟩
            obtain ⟨z, hz⟩ := GP.cell_nonempty a' c
            have hga : CellGridAdj (a, c) (a', c) := by
              unfold CellGridAdj; dsimp only [a']; split_ifs with hlt <;> dsimp only <;> wr_omega
            have hle' : (a'.1 - b.1 : ℤ).natAbs ≤ d := by
              dsimp only [a']; split_ifs with hlt <;> dsimp only <;> wr_omega
            exact (hstep_cell (a, c) (a', c) hga x hx z hz).trans (ih a' b hle' z hz y hy)
      obtain ⟨z, hz⟩ := GP.cell_nonempty rv ⟨0, by wr_omega⟩
      exact (hrow rv cv ⟨0, by wr_omega⟩ v hv_c z hz).trans
        (hcol ⟨0, by wr_omega⟩ rv ⟨0, by wr_omega⟩ z hz v_out hv_out_cell)
    intro v hv
    have hv_cl : Γ_mid.InClosedInner C_B v := (hV_eq v).mp hv
    by_cases hvC : Γ_mid.OnCycleVert C_B v
    · exact ⟨⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩, v_hit, hv_hit_mem,
        hcyc_reach v v_hit ((hOnC_iff v).mpr hvC) ((hOnC_iff v_hit).mpr hv_hit_onC)⟩
    · have hv_str : Γ_mid.InStrictInner C_B v := hv_cl.resolve_left hvC
      have hv_midV : v ∈ Γ_mid.verts := (PlaneGraph.mem_verts_iff Γ_mid v).mpr hv_str.1
      obtain ⟨wk⟩ := hGP_reach v hv_midV
      have hhitC : ∀ {a b : ℕ} (w : Γ_mid.adj.Walk a b),
          Γ_mid.InStrictInner C_B a → ¬ Γ_mid.InClosedInner C_B b →
          ∃ c_hit, Γ_mid.OnCycleVert C_B c_hit ∧ Γ_tgt.adj.Reachable a c_hit := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact (hb (Or.inr ha)).elim
        | @cons x y z hxy rest ih =>
          intro hx hz
          have hxy_D : Γ_tgt.adj.Adj x y := hEdge_pres x y hxy (Or.inl hx)
          by_cases hyC : Γ_mid.OnCycleVert C_B y
          · exact ⟨y, hyC, hxy_D.reachable⟩
          · have hy_str : Γ_mid.InStrictInner C_B y :=
              (Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hx hxy).resolve_left hyC
            obtain ⟨ch, hchC, hch_r⟩ := ih hy_str hz
            exact ⟨ch, hchC, hxy_D.reachable.trans hch_r⟩
      obtain ⟨c_hit, hc_hit_onC, hreach_c⟩ := hhitC wk hv_str hv_out_notIn
      exact ⟨⟨0, by wr_omega⟩, ⟨0, by wr_omega⟩, v_hit, hv_hit_mem,
        hreach_c.trans (hcyc_reach c_hit v_hit ((hOnC_iff c_hit).mpr hc_hit_onC) ((hOnC_iff v_hit).mpr hv_hit_onC))⟩
  obtain ⟨GP_inner, _, _⟩ :=
    gridPartition_absorb_remaining (by dsimp [M]; wr_omega : 0 < M) (by dsimp [M]; wr_omega : 0 < M)
      cell₀ hcell₀_sub hcell₀_ne hcell₀_disj hcell₀_conn hcell₀_adj hcell₀_outer hcell₀_reach
  exact ⟨{ ambient := GP_inner }⟩

/-! ## Section 4: Building an `FlpszInstance` and `2q`-workspace from a flat wall -/

/-- Helper 4a: Given a valid `G_mid` with a `(2 * (2q + 8)) × (2 * (2q + 8))` wall `W_mid`,
4-linked bag `B`, torso plane graph `Γ_mid`, separating cycle `C_B`, and restricted plane graph
`(Γ', C')`, construct the separation `(A', B')` of `G_delA` and `Bstar = B' + E(C')` together with
`InnerFlapVerts` and the edge/bridged-path lifting properties. -/
private theorem build_sep_and_Bstar
    {G_mid : Graph} (hGmid_v : G_mid.IsValid) {q : ℕ} (_hq : 1 ≤ q)
    (W_mid : Wall G_mid (2 * (2 * q + 8)) (2 * (2 * q + 8)))
    {G_delA : FinSimpleGraph} (hGmid_adj_iff : ∀ u v, G_mid.adj.Adj u v ↔ G_delA.adj.Adj u v)
    {B : Finset ℕ}
    (hB_in_comp : ∀ v ∈ B, v ∈ W_mid.compassVerts)
    (hcomp_in_delA : ∀ x ∈ W_mid.compassVerts, x ∈ G_delA.verts)
    (Γ_mid : PlaneGraph) (hΓV : Γ_mid.verts = B) (hΓA : Γ_mid.adj = setTorso W_mid.compassGraph B)
    (C_B : List (Fin Γ_mid.map.F)) (hC_B_real : Γ_mid.IsRealCycle C_B)
    (hperB_out : ∀ v ∈ W_mid.perimeterVerts, v ∈ B → ¬ Γ_mid.InClosedInner C_B v)
    (hper_out_nbr : ∀ w ∈ W_mid.perimeterVerts, w ∉ B →
      ∃ b, b ∈ omittedCompNbrs W_mid.compassGraph B w ∧ ¬ Γ_mid.InClosedInner C_B b)
    (Γ' : PlaneGraph) (C' : List (Fin Γ'.map.F))
    (hΓ'_verts : ∀ v, v ∈ Γ'.verts ↔ Γ_mid.InClosedInner C_B v)
    (hΓ'_sub : Γ'.verts ⊆ Γ_mid.verts)
    (hΓ'_edge_in : ∀ u v, Γ_mid.adj.Adj u v →
      (Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v) → Γ'.adj.Adj u v)
    (hΓ'_bounds : Γ'.BoundsOuterFace C')
    (hΓ'_onC : ∀ v, Γ'.OnCycleVert C' v ↔ Γ_mid.OnCycleVert C_B v) :
    ∃ (InnerFlapVerts : Finset ℕ) (A' B' Bstar : FinSimpleGraph),
      G_delA.IsSep A' B' ∧
      Bstar.verts = B'.verts ∧
      B'.verts = Γ'.verts ∪ InnerFlapVerts ∧
      Disjoint InnerFlapVerts Γ'.verts ∧
      B'.adj ≤ Bstar.adj ∧
      (∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
        Γ_mid.OnCycleVert C_B u ∧ Γ_mid.OnCycleVert C_B v) ∧
      (∀ v, v ∈ A'.verts ∩ B'.verts ↔ Γ_mid.OnCycleVert C_B v) ∧
      (∀ w, w ∈ InnerFlapVerts ↔
        w < G_mid.n ∧ w ∈ W_mid.compassVerts ∧ w ∉ B ∧
        ∃ u ∈ omittedCompNbrs W_mid.compassGraph B w, Γ_mid.InStrictInner C_B u) ∧
      (∀ u v, Bstar.adj.Adj u v → u ∈ Γ'.verts → v ∈ Γ'.verts → Γ'.adj.Adj u v) ∧
      (∀ u v, Bstar.adj.Adj u v → u ∈ InnerFlapVerts → W_mid.compassGraph.adj.Adj u v) ∧
      (∀ x y, W_mid.compassGraph.adj.Adj x y → x ∈ InnerFlapVerts → y ∈ Γ'.verts ∪ InnerFlapVerts →
        Bstar.adj.Adj x y) ∧
      (∀ c ∈ C', ∃ u v, Γ'.map.lab c = some u ∧ Γ'.map.lab (Γ'.map.t0 c) = some v ∧
        Bstar.adj.Adj u v ∧ u ∈ Γ'.verts ∧ v ∈ Γ'.verts) ∧
      (∀ u v, Γ_mid.adj.Adj u v → (Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v) →
        u ∈ Γ'.verts ∧ v ∈ Γ'.verts ∧
        (Bstar.adj.Adj u v ∨
          ∃ (w₁ w₂ : ℕ) (hw₁ : w₁ ∈ Bstar.verts \ Γ'.verts) (hw₂ : w₂ ∈ Bstar.verts \ Γ'.verts),
            (Bstar.adj.induce ((Bstar.verts \ Γ'.verts : Finset ℕ) : Set ℕ)).Reachable
              ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ∧
            Bstar.adj.Adj u w₁ ∧ Bstar.adj.Adj w₂ v)) := by
  classical
  have hΓ'_sub_B : Γ'.verts ⊆ B := fun v hv => hΓV ▸ hΓ'_sub hv
  let isInnerOmitted (w : ℕ) : Prop :=
    w < G_mid.n ∧ w ∈ W_mid.compassVerts ∧ w ∉ B ∧
      ∃ u ∈ omittedCompNbrs W_mid.compassGraph B w, Γ_mid.InStrictInner C_B u
  let InnerFlapVerts : Finset ℕ := (Finset.range G_mid.n).filter fun w => isInnerOmitted w
  have hmem_IFV : ∀ w, w ∈ InnerFlapVerts ↔ isInnerOmitted w := fun w => by
    simp only [InnerFlapVerts, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun h => h.1
  have hIFV_not_per : ∀ w ∈ InnerFlapVerts, w ∉ W_mid.perimeterVerts := by
    intro w hw hw_per
    obtain ⟨hw_lt, _, hw_nB, u, hu_nbr, hu_str⟩ := (hmem_IFV w).mp hw
    obtain ⟨b, hb_nbr, hb_out⟩ := hper_out_nbr w hw_per hw_nB
    have hub_ne : u ≠ b := fun heq => hb_out (Or.inr (heq ▸ hu_str))
    obtain ⟨huB, x₁, hx₁, hr₁, hadj₁⟩ :=
      (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hu_nbr
    obtain ⟨hbB, x₂, hx₂, hr₂, hadj₂⟩ :=
      (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hb_nbr
    have hadj_ub : Γ_mid.adj.Adj u b := by
      rw [hΓA]
      exact ⟨hub_ne, huB, hbB, Or.inr ⟨x₁, hx₁, x₂, hx₂, hr₁.symm.trans hr₂, hadj₁, hadj₂⟩⟩
    exact Γ_mid.not_inStrictInner_of_adj_not_inClosedInner hC_B_real.1 hb_out hadj_ub.symm hu_str
  have hIFV_nbrs_in_Γ' : ∀ w ∈ InnerFlapVerts, ∀ b ∈ omittedCompNbrs W_mid.compassGraph B w,
      b ∈ Γ'.verts := by
    intro w hw b hb_nbr
    obtain ⟨hw_lt, _, hw_nB, u, hu_nbr, hu_str⟩ := (hmem_IFV w).mp hw
    by_cases hbu : b = u
    · subst hbu; exact (hΓ'_verts b).mpr (Or.inr hu_str)
    · obtain ⟨huB, x₁, hx₁, hr₁, hadj₁⟩ :=
        (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hu_nbr
      obtain ⟨hbB, x₂, hx₂, hr₂, hadj₂⟩ :=
        (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hb_nbr
      have hadj_ub : Γ_mid.adj.Adj u b := by
        rw [hΓA]
        exact ⟨Ne.symm hbu, huB, hbB, Or.inr ⟨x₁, hx₁, x₂, hx₂, hr₁.symm.trans hr₂, hadj₁, hadj₂⟩⟩
      exact (hΓ'_verts b).mpr (Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hu_str hadj_ub)
  have hIFV_disj_Γ' : Disjoint InnerFlapVerts Γ'.verts :=
    Finset.disjoint_left.mpr fun w hw hΓ => ((hmem_IFV w).mp hw).2.2.1 (hΓ'_sub_B hΓ)
  let V_B' : Finset ℕ := Γ'.verts ∪ InnerFlapVerts
  have hVB'_sub_comp : ∀ v ∈ V_B', v ∈ W_mid.compassVerts := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact hB_in_comp v (hΓ'_sub_B h1)
    · exact ((hmem_IFV v).mp h2).2.1
  have hVB'_sub_delA : V_B' ⊆ G_delA.verts := fun v hv => hcomp_in_delA v (hVB'_sub_comp v hv)
  have hmid_to_comp : ∀ x y, G_mid.adj.Adj x y →
      x ∈ W_mid.compassVerts → y ∈ W_mid.compassVerts → W_mid.compassGraph.adj.Adj x y := by
    intro x y hxy hx_c hy_c
    rcases hxy with ⟨hne, e, he, hdir⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨hne, G_mid.edge ⟨idx, hidx⟩, (W_mid.compassGraph_edge_mem_iff _).mpr ⟨⟨idx, hidx⟩, rfl, ?_, ?_⟩, hdir⟩
    · rcases hdir with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm ▸ hx_c
      · exact h1.symm ▸ hy_c
    · rcases hdir with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ hy_c
      · exact h2.symm ▸ hx_c
  have hsep_closed : ∀ x y, G_delA.adj.Adj x y → x ∈ V_B' → ¬ Γ_mid.OnCycleVert C_B x →
      y ∈ V_B' := by
    intro x y hxy hx hx_nC
    have hxy_mid : G_mid.adj.Adj x y := (hGmid_adj_iff x y).mpr hxy
    have hx_comp : x ∈ W_mid.compassVerts := hVB'_sub_comp x hx
    have hx_nper : x ∉ W_mid.perimeterVerts := by
      rcases Finset.mem_union.mp hx with hxΓ | hxI
      · intro hxper; exact hperB_out x hxper (hΓ'_sub_B hxΓ) ((hΓ'_verts x).mp hxΓ)
      · exact hIFV_not_per x hxI
    have hy_lt : y < G_mid.n := (hGmid_v.adj_lt hxy_mid).2
    have hy_comp : y ∈ W_mid.compassVerts := by
      by_cases hy_per : y ∈ W_mid.perimeterVerts
      · exact Or.inl hy_per
      · rcases hx_comp with hxP | ⟨hx_lt, _, u, hu_in, hr⟩
        · exact absurd hxP hx_nper
        · exact Or.inr ⟨hy_lt, hy_per, u, hu_in, hr.tail ⟨hx_lt, hy_lt, hx_nper, hy_per, hxy_mid⟩⟩
    have hxy_comp : W_mid.compassGraph.adj.Adj x y := hmid_to_comp x y hxy_mid hx_comp hy_comp
    rcases Finset.mem_union.mp hx with hxΓ | hxI
    · have hx_str : Γ_mid.InStrictInner C_B x := ((hΓ'_verts x).mp hxΓ).resolve_left hx_nC
      by_cases hyB : y ∈ B
      · have hxy_Γ : Γ_mid.adj.Adj x y := by
          rw [hΓA]; exact ⟨hxy_comp.ne, hΓ'_sub_B hxΓ, hyB, Or.inl hxy_comp⟩
        exact Finset.mem_union_left _ ((hΓ'_verts y).mpr (Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hx_str hxy_Γ))
      · refine Finset.mem_union_right _ ((hmem_IFV y).mpr ⟨hy_lt, hy_comp, hyB, x, ?_, hx_str⟩)
        exact (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hy_lt, hyB⟩).mpr
          ⟨hΓ'_sub_B hxΓ, y, ⟨hy_lt, hyB⟩, SimpleGraph.Reachable.refl _, hxy_comp.symm⟩
    · obtain ⟨hx_lt, _, hx_nB, u, hu_nbr, hu_str⟩ := (hmem_IFV x).mp hxI
      by_cases hyB : y ∈ B
      · have hy_nbr : y ∈ omittedCompNbrs W_mid.compassGraph B x :=
          (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hx_lt, hx_nB⟩).mpr
            ⟨hyB, x, ⟨hx_lt, hx_nB⟩, SimpleGraph.Reachable.refl _, hxy_comp⟩
        exact Finset.mem_union_left _ (hIFV_nbrs_in_Γ' x hxI y hy_nbr)
      · have hstep : (W_mid.compassGraph.adj.induce {v | v < W_mid.compassGraph.n ∧ v ∉ B}).Adj
            ⟨x, hx_lt, hx_nB⟩ ⟨y, hy_lt, hyB⟩ := hxy_comp
        obtain ⟨huB, x₁, hx₁, hr₁, hadj₁⟩ :=
          (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hx_lt, hx_nB⟩).mp hu_nbr
        refine Finset.mem_union_right _ ((hmem_IFV y).mpr ⟨hy_lt, hy_comp, hyB, u, ?_, hu_str⟩)
        exact (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hy_lt, hyB⟩).mpr
          ⟨huB, x₁, hx₁, hstep.reachable.symm.trans hr₁, hadj₁⟩
  let C_verts : Finset ℕ := Γ'.verts.filter fun v => Γ_mid.OnCycleVert C_B v
  have hC_verts_iff : ∀ v, v ∈ C_verts ↔ Γ_mid.OnCycleVert C_B v := fun v => by
    simp only [C_verts, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (hΓ'_verts v).mpr (Or.inl h)
  let B' : FinSimpleGraph :=
    { verts := V_B'
      adj :=
        { Adj := fun u v => G_delA.adj.Adj u v ∧ u ∈ V_B' ∧ v ∈ V_B' ∧
            (¬ Γ_mid.OnCycleVert C_B u ∨ ¬ Γ_mid.OnCycleVert C_B v)
          symm := ⟨fun _ _ ⟨h, hu, hv, hnc⟩ => ⟨h.symm, hv, hu, hnc.symm⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => G_delA.adj.loopless.irrefl _ h⟩ }
      adj_verts := fun _ _ ⟨_, hu, hv, _⟩ => ⟨hu, hv⟩ }
  let A' : FinSimpleGraph :=
    { verts := (G_delA.verts \ V_B') ∪ C_verts
      adj :=
        { Adj := fun u v => G_delA.adj.Adj u v ∧ ¬ B'.adj.Adj u v
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 h.symm⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ => G_delA.adj.loopless.irrefl _ h⟩ }
      adj_verts := fun u v ⟨huv, hnotB⟩ => by
        have ⟨hu, hv⟩ := G_delA.adj_verts u v huv
        constructor
        · by_cases huB : u ∈ V_B'
          · by_cases huC : Γ_mid.OnCycleVert C_B u
            · exact Finset.mem_union_right _ ((hC_verts_iff u).mpr huC)
            · exact absurd ⟨huv, huB, hsep_closed u v huv huB huC, Or.inl huC⟩ hnotB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huB⟩)
        · by_cases hvB : v ∈ V_B'
          · by_cases hvC : Γ_mid.OnCycleVert C_B v
            · exact Finset.mem_union_right _ ((hC_verts_iff v).mpr hvC)
            · exact absurd ⟨huv, hsep_closed v u huv.symm hvB hvC, hvB, Or.inr hvC⟩ hnotB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvB⟩) }
  have hsep : G_delA.IsSep A' B' := by
    refine ⟨⟨fun v hv => ?_, fun _ _ h => h.1⟩, ⟨hVB'_sub_delA, fun _ _ h => h.1⟩, ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hv with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).1
      · exact hVB'_sub_delA (Finset.mem_union_left _ (Finset.mem_filter.mp h2).1)
    · ext v; simp only [A', B', Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hv; by_cases h : v ∈ V_B'; exact Or.inr h; exact Or.inl (Or.inl ⟨hv, h⟩)
      · rintro ((⟨hv, _⟩ | hvC) | hvB)
        · exact hv
        · exact hVB'_sub_delA (Finset.mem_union_left _ (Finset.mem_filter.mp hvC).1)
        · exact hVB'_sub_delA hvB
    · intro u v; constructor
      · intro h; by_cases hB' : B'.adj.Adj u v; exact Or.inr hB'; exact Or.inl ⟨h, hB'⟩
      · rintro (⟨h, _⟩ | h); exact h; exact h.1
    · intro u v ⟨⟨_, hnot⟩, hB'⟩; exact hnot hB'
  have hsep_inter : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ Γ_mid.OnCycleVert C_B v := by
    intro v
    simp only [A', B', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, hC_verts_iff]
    constructor
    · rintro ⟨(⟨_, hnot⟩ | hC), hvB⟩
      · exact absurd hvB hnot
      · exact hC
    · intro hC
      exact ⟨Or.inr hC, Finset.mem_union_left _ ((hΓ'_verts v).mpr (Or.inl hC))⟩
  let isC'Edge (u v : ℕ) : Prop :=
    ∃ c ∈ C', (Γ'.map.lab c = some u ∧ Γ'.map.lab (Γ'.map.t0 c) = some v) ∨
              (Γ'.map.lab c = some v ∧ Γ'.map.lab (Γ'.map.t0 c) = some u)
  have hisC'Edge_adj : ∀ u v, isC'Edge u v → Γ'.adj.Adj u v := by
    rintro u v ⟨c, hc, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨c, hΓ'_bounds.1.2 c hc, hu, hv⟩
    · exact ⟨Γ'.map.t0 c, (Γ'.map_valid.2.1 c).1.trans (hΓ'_bounds.1.2 c hc), hu,
        by rw [Γ'.map_valid.1.1.t0_t0]; exact hv⟩
  have hisC'Edge_onC : ∀ u v, isC'Edge u v → Γ_mid.OnCycleVert C_B u ∧ Γ_mid.OnCycleVert C_B v := by
    rintro u v ⟨c, hc, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · have hc_next : Γ'.OnCycleVert C' v := by
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        exact ⟨C'[(i + 1) % C'.length]'(Nat.mod_lt _ hΓ'_bounds.1.1.1), List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex Γ'.map_valid.1 (hΓ'_bounds.1.1.2.2.2 ⟨i, hi⟩).symm).trans hv⟩
      exact ⟨(hΓ'_onC u).mp ⟨c, hc, hu⟩, (hΓ'_onC v).mp hc_next⟩
    · have hc_next : Γ'.OnCycleVert C' u := by
        rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
        exact ⟨C'[(i + 1) % C'.length]'(Nat.mod_lt _ hΓ'_bounds.1.1.1), List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex Γ'.map_valid.1 (hΓ'_bounds.1.1.2.2.2 ⟨i, hi⟩).symm).trans hu⟩
      exact ⟨(hΓ'_onC u).mp hc_next, (hΓ'_onC v).mp ⟨c, hc, hv⟩⟩
  let Bstar : FinSimpleGraph :=
    { verts := V_B'
      adj :=
        { Adj := fun u v => B'.adj.Adj u v ∨ isC'Edge u v
          symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
            (fun ⟨c, hc, h⟩ => Or.inr ⟨c, hc, h.symm⟩)⟩
          loopless := ⟨fun u h => h.elim (B'.adj.loopless.irrefl u)
            (fun h => Γ'.adj.loopless.irrefl u (hisC'Edge_adj u u h))⟩ }
      adj_verts := fun u v h => h.elim (B'.adj_verts u v) fun h =>
        let ⟨hu, hv⟩ := hisC'Edge_onC u v h
        ⟨Finset.mem_union_left _ ((hΓ'_verts u).mpr (Or.inl hu)),
         Finset.mem_union_left _ ((hΓ'_verts v).mpr (Or.inl hv))⟩ }
  have hcomp_to_Bstar : ∀ a b, W_mid.compassGraph.adj.Adj a b → a ∈ V_B' → b ∈ V_B' →
      (a ∈ InnerFlapVerts ∨ b ∈ InnerFlapVerts) → Bstar.adj.Adj a b := by
    intro a b hab haV hbV hI
    have hmid : G_mid.adj.Adj a b := by
      rcases hab with ⟨hne', e, he, hdir⟩
      obtain ⟨idx, hidx, _, _⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
      exact ⟨hne', e, hidx ▸ List.getElem_mem idx.2, hdir⟩
    have hnc' : ¬ Γ_mid.OnCycleVert C_B a ∨ ¬ Γ_mid.OnCycleVert C_B b := by
      rcases hI with haI | hbI
      · exact Or.inl fun h => Finset.disjoint_left.mp hIFV_disj_Γ' haI ((hΓ'_verts a).mpr (Or.inl h))
      · exact Or.inr fun h => Finset.disjoint_left.mp hIFV_disj_Γ' hbI ((hΓ'_verts b).mpr (Or.inl h))
    exact Or.inl ⟨(hGmid_adj_iff a b).mp hmid, haV, hbV, hnc'⟩
  refine ⟨InnerFlapVerts, A', B', Bstar, hsep, rfl, rfl, hIFV_disj_Γ',
    fun _ _ h => Or.inl h,
    fun u v hst hnot => hisC'Edge_onC u v (hst.resolve_left hnot),
    hsep_inter, hmem_IFV, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv hu hv
    rcases huv with ⟨hdel, _, _, hnc⟩ | hce
    · have hcomp : W_mid.compassGraph.adj.Adj u v :=
        hmid_to_comp u v ((hGmid_adj_iff u v).mpr hdel)
          (hB_in_comp u (hΓ'_sub_B hu)) (hB_in_comp v (hΓ'_sub_B hv))
      have hΓmid_uv : Γ_mid.adj.Adj u v := by
        rw [hΓA]; exact ⟨hcomp.ne, hΓ'_sub_B hu, hΓ'_sub_B hv, Or.inl hcomp⟩
      have hstr : Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v := by
        rcases hnc with hu_nC | hv_nC
        · exact Or.inl (((hΓ'_verts u).mp hu).resolve_left hu_nC)
        · exact Or.inr (((hΓ'_verts v).mp hv).resolve_left hv_nC)
      exact hΓ'_edge_in u v hΓmid_uv hstr
    · exact hisC'Edge_adj u v hce
  · intro x y hxy hxI
    have hxyB' : B'.adj.Adj x y := hxy.resolve_right fun hce =>
      Finset.disjoint_left.mp hIFV_disj_Γ' hxI ((hΓ'_verts x).mpr (Or.inl (hisC'Edge_onC x y hce).1))
    exact hmid_to_comp x y ((hGmid_adj_iff x y).mpr hxyB'.1)
      (hVB'_sub_comp x hxyB'.2.1) (hVB'_sub_comp y hxyB'.2.2.1)
  · intro x y hxy hxI hyV
    exact hcomp_to_Bstar x y hxy (Finset.mem_union_right _ hxI) hyV (Or.inl hxI)
  · intro c hc
    have hreal := hΓ'_bounds.1.2 c hc
    obtain ⟨hu_ne, hv_ne, _⟩ := Γ'.map_valid.2.2.1 c hreal
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hu_ne
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hv_ne
    have huΓ : u ∈ Γ'.verts := (PlaneGraph.mem_verts_iff Γ' u).mpr ⟨c, hu⟩
    have hvΓ : v ∈ Γ'.verts := (PlaneGraph.mem_verts_iff Γ' v).mpr ⟨Γ'.map.t0 c, hv⟩
    exact ⟨u, v, hu, hv, Or.inr ⟨c, hc, Or.inl ⟨hu, hv⟩⟩, huΓ, hvΓ⟩
  · intro u v huv hstr
    have huΓ : u ∈ Γ'.verts := (hΓ'_verts u).mpr (by
      rcases hstr with hu | hv
      · exact Or.inr hu
      · exact Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hv huv.symm)
    have hvΓ : v ∈ Γ'.verts := (hΓ'_verts v).mpr (by
      rcases hstr with hu | hv
      · exact Γ_mid.adj_closedInner_of_strictInner hC_B_real.1 hu huv
      · exact Or.inr hv)
    refine ⟨huΓ, hvΓ, ?_⟩
    have hnc : ¬ Γ_mid.OnCycleVert C_B u ∨ ¬ Γ_mid.OnCycleVert C_B v :=
      hstr.imp (fun h => h.2.1) (fun h => h.2.1)
    rw [hΓA] at huv
    rcases huv with ⟨_, huB, hvB, hreal | ⟨w₁, hw₁, w₂, hw₂, hreach, hw₁u, hw₂v⟩⟩
    · left
      have hmid : G_mid.adj.Adj u v := by
        rcases hreal with ⟨hne', e, he, hdir⟩
        obtain ⟨idx, hidx, _, _⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
        exact ⟨hne', e, hidx ▸ List.getElem_mem idx.2, hdir⟩
      exact Or.inl ⟨(hGmid_adj_iff u v).mp hmid, Finset.mem_union_left _ huΓ, Finset.mem_union_left _ hvΓ, hnc⟩
    · right
      have hcomp_in_IFV : ∀ x (hx : x < W_mid.compassGraph.n ∧ x ∉ B),
          (W_mid.compassGraph.adj.induce {z | z < W_mid.compassGraph.n ∧ z ∉ B}).Reachable ⟨w₁, hw₁⟩ ⟨x, hx⟩ →
          x ∈ InnerFlapVerts := by
        intro x hx hrx
        have hx_comp : x ∈ W_mid.compassVerts := by
          have hw₁_comp : w₁ ∈ W_mid.compassVerts := by
            rcases hw₁u with ⟨_, e, he, hdir⟩
            obtain ⟨_, rfl, h1, h2⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
            rcases hdir with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact h1'.symm ▸ h1
            · exact h2'.symm ▸ h2
          have hwalk_comp : ∀ {a b : {z | z < W_mid.compassGraph.n ∧ z ∉ B}}
              (wk : (W_mid.compassGraph.adj.induce {z | z < W_mid.compassGraph.n ∧ z ∉ B}).Walk a b),
              a.1 ∈ W_mid.compassVerts → b.1 ∈ W_mid.compassVerts := by
            intro a b wk
            induction wk with
            | nil => exact id
            | @cons p q r hpq _ ih =>
              intro _
              apply ih
              rcases hpq with ⟨_, e, he, hdir⟩
              obtain ⟨_, rfl, h1, h2⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
              rcases hdir with ⟨_, h2'⟩ | ⟨h1', _⟩
              · simpa [h2'] using h2
              · simpa [h1'] using h1
          obtain ⟨wk⟩ := hrx
          exact hwalk_comp wk hw₁_comp
        refine (hmem_IFV x).mpr ⟨hx.1, hx_comp, hx.2, ?_⟩
        rcases hstr with hu_str | hv_str
        · exact ⟨u, (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) hx).mpr ⟨huB, w₁, hw₁, hrx.symm, hw₁u⟩, hu_str⟩
        · exact ⟨v, (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) hx).mpr ⟨hvB, w₂, hw₂, hrx.symm.trans hreach, hw₂v⟩, hv_str⟩
      have hw₁_IFV : w₁ ∈ InnerFlapVerts := hcomp_in_IFV w₁ hw₁ (SimpleGraph.Reachable.refl _)
      have hw₂_IFV : w₂ ∈ InnerFlapVerts := hcomp_in_IFV w₂ hw₂ hreach
      have hw₁_sd : w₁ ∈ Bstar.verts \ Γ'.verts :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw₁_IFV,
          fun h => Finset.disjoint_left.mp hIFV_disj_Γ' hw₁_IFV h⟩
      have hw₂_sd : w₂ ∈ Bstar.verts \ Γ'.verts :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw₂_IFV,
          fun h => Finset.disjoint_left.mp hIFV_disj_Γ' hw₂_IFV h⟩
      have hreach_Bstar : (Bstar.adj.induce ((Bstar.verts \ Γ'.verts : Finset ℕ) : Set ℕ)).Reachable
          ⟨w₁, hw₁_sd⟩ ⟨w₂, hw₂_sd⟩ := by
        obtain ⟨wk⟩ := hreach
        have hrec : ∀ {a b : {z | z < W_mid.compassGraph.n ∧ z ∉ B}}
            (p : (W_mid.compassGraph.adj.induce {z | z < W_mid.compassGraph.n ∧ z ∉ B}).Walk a b)
            (hra : (W_mid.compassGraph.adj.induce {z | z < W_mid.compassGraph.n ∧ z ∉ B}).Reachable ⟨w₁, hw₁⟩ a),
            (Bstar.adj.induce ((Bstar.verts \ Γ'.verts : Finset ℕ) : Set ℕ)).Reachable
              ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hcomp_in_IFV a.1 a.2 hra),
                fun h => Finset.disjoint_left.mp hIFV_disj_Γ' (hcomp_in_IFV a.1 a.2 hra) h⟩⟩
              ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hcomp_in_IFV b.1 b.2 (hra.trans ⟨p⟩)),
                fun h => Finset.disjoint_left.mp hIFV_disj_Γ' (hcomp_in_IFV b.1 b.2 (hra.trans ⟨p⟩)) h⟩⟩ := by
          intro a b p
          induction p with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy rest ih =>
            intro hrx
            have hrx_I := hcomp_in_IFV x.1 x.2 hrx
            have hry := hrx.trans (SimpleGraph.Adj.reachable hxy)
            have hry_I := hcomp_in_IFV y.1 y.2 hry
            have hxy_B : Bstar.adj.Adj x.1 y.1 :=
              hcomp_to_Bstar x.1 y.1 hxy (Finset.mem_union_right _ hrx_I) (Finset.mem_union_right _ hry_I) (Or.inl hrx_I)
            have hadj_ind : (Bstar.adj.induce ((Bstar.verts \ Γ'.verts : Finset ℕ) : Set ℕ)).Adj
                ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hrx_I,
                  fun h => Finset.disjoint_left.mp hIFV_disj_Γ' hrx_I h⟩⟩
                ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hry_I,
                  fun h => Finset.disjoint_left.mp hIFV_disj_Γ' hry_I h⟩⟩ := hxy_B
            exact hadj_ind.reachable.trans (ih hry)
        exact hrec wk (SimpleGraph.Reachable.refl _)
      exact ⟨w₁, w₂, hw₁_sd, hw₂_sd, hreach_Bstar,
        hcomp_to_Bstar u w₁ hw₁u.symm (Finset.mem_union_left _ huΓ) (Finset.mem_union_right _ hw₁_IFV) (Or.inr hw₁_IFV),
        hcomp_to_Bstar w₂ v hw₂v (Finset.mem_union_right _ hw₂_IFV) (Finset.mem_union_left _ hvΓ) (Or.inl hw₂_IFV)⟩

/-- Helper 4b: Given `Bstar` and `InnerFlapVerts` from `build_sep_and_Bstar`, build a
`CFlatDecomp Bstar` with `D.plane = Γ'`, `D.outerCycle = C'`, and `D.G0.verts = Γ'.verts`. -/
private theorem build_cFlatDecomp_on_Bstar
    {G_mid : Graph} {q : ℕ} (hq : 1 ≤ q)
    (W_mid : Wall G_mid (2 * (2 * q + 8)) (2 * (2 * q + 8)))
    {B : Finset ℕ} (hB : IsLinkedBag W_mid.compassGraph W_mid.cornerList.toFinset B 4)
    (Γ_mid : PlaneGraph) (hΓV : Γ_mid.verts = B) (hΓA : Γ_mid.adj = setTorso W_mid.compassGraph B)
    (hΓ_tri : ∀ a b c : ℕ, a ∈ B → b ∈ B → c ∈ B →
      a ∉ W_mid.cornerList → b ∉ W_mid.cornerList → c ∉ W_mid.cornerList →
      Γ_mid.adj.Adj a b → Γ_mid.adj.Adj b c → Γ_mid.adj.Adj c a →
      Γ_mid.HasFiniteTriangleFace a b c)
    (C_B : List (Fin Γ_mid.map.F))
    (hperB_out : ∀ v ∈ W_mid.perimeterVerts, v ∈ B → ¬ Γ_mid.InClosedInner C_B v)
    (Γ' : PlaneGraph) (C' : List (Fin Γ'.map.F))
    (hΓ'_verts : ∀ v, v ∈ Γ'.verts ↔ Γ_mid.InClosedInner C_B v)
    (hΓ'_sub : Γ'.verts ⊆ Γ_mid.verts)
    (hΓ'_edge_in : ∀ u v, Γ_mid.adj.Adj u v →
      (Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v) → Γ'.adj.Adj u v)
    (hΓ'_bounds : Γ'.BoundsOuterFace C')
    (hΓ'_tri : ∀ a b c, Γ_mid.HasFiniteTriangleFace a b c →
      (Γ_mid.InStrictInner C_B a ∨ Γ_mid.InStrictInner C_B b ∨ Γ_mid.InStrictInner C_B c) →
      Γ'.HasFiniteTriangleFace a b c)
    {InnerFlapVerts : Finset ℕ} {Bstar : FinSimpleGraph}
    (hBstar_verts : Bstar.verts = Γ'.verts ∪ InnerFlapVerts)
    (hIFV_disj_Γ' : Disjoint InnerFlapVerts Γ'.verts)
    (hmem_IFV : ∀ w, w ∈ InnerFlapVerts ↔
      w < G_mid.n ∧ w ∈ W_mid.compassVerts ∧ w ∉ B ∧
      ∃ u ∈ omittedCompNbrs W_mid.compassGraph B w, Γ_mid.InStrictInner C_B u)
    (hG0_adj_le : ∀ u v, Bstar.adj.Adj u v → u ∈ Γ'.verts → v ∈ Γ'.verts → Γ'.adj.Adj u v)
    (hIFV_to_comp : ∀ u v, Bstar.adj.Adj u v → u ∈ InnerFlapVerts → W_mid.compassGraph.adj.Adj u v)
    (hcomp_to_Bstar : ∀ x y, W_mid.compassGraph.adj.Adj x y → x ∈ InnerFlapVerts →
      y ∈ Γ'.verts ∪ InnerFlapVerts → Bstar.adj.Adj x y)
    (houter_in : ∀ c ∈ C', ∃ u v, Γ'.map.lab c = some u ∧ Γ'.map.lab (Γ'.map.t0 c) = some v ∧
      Bstar.adj.Adj u v ∧ u ∈ Γ'.verts ∧ v ∈ Γ'.verts) :
    ∃ D : CFlatDecomp Bstar,
      D.plane.map = Γ'.map ∧ D.plane.outerFace.1 = Γ'.outerFace.1 ∧
      D.outerCycle.map Fin.val = C'.map Fin.val ∧ D.G0.verts = Γ'.verts := by
  classical
  have h2M : 2 ≤ 2 * (2 * q + 8) := by wr_omega
  have hΓ'_sub_B : Γ'.verts ⊆ B := fun v hv => hΓV ▸ hΓ'_sub hv
  let G0 : FinSimpleGraph :=
    { verts := Γ'.verts
      adj :=
        { Adj := fun u v => Bstar.adj.Adj u v ∧ u ∈ Γ'.verts ∧ v ∈ Γ'.verts
          symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
          loopless := ⟨fun u ⟨h, _⟩ => Bstar.adj.loopless.irrefl u h⟩ }
      adj_verts := fun _ _ ⟨_, hu, hv⟩ => ⟨hu, hv⟩ }
  let offComp (w : ℕ) : Finset ℕ :=
    InnerFlapVerts.filter fun x =>
      ∃ (hw : w < W_mid.compassGraph.n ∧ w ∉ B) (hx : x < W_mid.compassGraph.n ∧ x ∉ B),
        (W_mid.compassGraph.adj.induce {v | v < W_mid.compassGraph.n ∧ v ∉ B}).Reachable
          ⟨w, hw⟩ ⟨x, hx⟩
  let compSet : Finset (Finset ℕ) := InnerFlapVerts.image offComp
  let flapOfComp (K : Finset ℕ) : FinSimpleGraph :=
    { verts := K ∪ (Γ'.verts.filter fun b => ∃ w ∈ K, Bstar.adj.Adj w b)
      adj :=
        { Adj := fun u v => Bstar.adj.Adj u v ∧
            ((u ∈ K ∧ v ∈ K) ∨
             (u ∈ K ∧ v ∈ Γ'.verts.filter fun b => ∃ w ∈ K, Bstar.adj.Adj w b) ∨
             (u ∈ Γ'.verts.filter (fun b => ∃ w ∈ K, Bstar.adj.Adj w b) ∧ v ∈ K))
          symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, by tauto⟩⟩
          loopless := ⟨fun u ⟨h, _⟩ => Bstar.adj.loopless.irrefl u h⟩ }
      adj_verts := fun _ _ ⟨_, hc⟩ => by
        rcases hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
        · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
        · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩ }
  let compList : List (Finset ℕ) := compSet.toList
  have hcompList_nodup : compList.Nodup := Finset.nodup_toList compSet
  let flaps : List FinSimpleGraph := compList.map flapOfComp
  have hcomp_props : ∀ K ∈ compList, ∃ w ∈ InnerFlapVerts, K = offComp w ∧
      K ⊆ InnerFlapVerts ∧
      (∀ x ∈ K, ∀ y, Bstar.adj.Adj x y → y ∈ Γ'.verts → y ∈ omittedCompNbrs W_mid.compassGraph B w) ∧
      (∀ x ∈ K, ∀ y, Bstar.adj.Adj x y → y ∉ Γ'.verts → y ∈ K) ∧
      (∀ b ∈ (flapOfComp K).verts ∩ G0.verts, b ∈ omittedCompNbrs W_mid.compassGraph B w) := by
    intro K hK
    obtain ⟨w, hw_IFV, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hK)
    have ⟨hw_lt, _, hw_nB, _, _, _⟩ := (hmem_IFV w).mp hw_IFV
    have hK_sub : offComp w ⊆ InnerFlapVerts := Finset.filter_subset _ _
    have hnbr : ∀ x ∈ offComp w, ∀ y, Bstar.adj.Adj x y → y ∈ Γ'.verts →
        y ∈ omittedCompNbrs W_mid.compassGraph B w := by
      intro x hx y hxy hyΓ
      obtain ⟨hxI, _, hx', hr⟩ := Finset.mem_filter.mp hx
      exact (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mpr
        ⟨hΓ'_sub_B hyΓ, x, hx', hr, hIFV_to_comp x y hxy hxI⟩
    have hstep : ∀ x ∈ offComp w, ∀ y, Bstar.adj.Adj x y → y ∉ Γ'.verts → y ∈ offComp w := by
      intro x hx y hxy hy_nΓ
      obtain ⟨hxI, _, hx', hr⟩ := Finset.mem_filter.mp hx
      have hyV : y ∈ Γ'.verts ∪ InnerFlapVerts := hBstar_verts ▸ (Bstar.adj_verts x y hxy).2
      have hyI : y ∈ InnerFlapVerts := (Finset.mem_union.mp hyV).resolve_left hy_nΓ
      have ⟨hy_lt, _, hy_nB, _, _, _⟩ := (hmem_IFV y).mp hyI
      have hstep' : (W_mid.compassGraph.adj.induce {v | v < W_mid.compassGraph.n ∧ v ∉ B}).Adj
          ⟨x, hx'⟩ ⟨y, ⟨hy_lt, hy_nB⟩⟩ := hIFV_to_comp x y hxy hxI
      exact Finset.mem_filter.mpr ⟨hyI, ⟨hw_lt, hw_nB⟩, ⟨hy_lt, hy_nB⟩, hr.trans hstep'.reachable⟩
    refine ⟨w, hw_IFV, rfl, hK_sub, hnbr, hstep, ?_⟩
    intro b hb
    obtain ⟨hbF, hbG0⟩ := Finset.mem_inter.mp hb
    rcases Finset.mem_union.mp hbF with hbK | hbN
    · exact (Finset.disjoint_left.mp hIFV_disj_Γ' (hK_sub hbK) hbG0).elim
    · obtain ⟨_, x, hxK, hxb⟩ := Finset.mem_filter.mp hbN
      exact hnbr x hxK b hxb hbG0
  have hcomp_disj : ∀ i j : Fin compList.length, i ≠ j → Disjoint compList[i] compList[j] := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨w₁, _, heq₁, _⟩ := hcomp_props compList[i] (List.getElem_mem i.2)
    obtain ⟨w₂, _, heq₂, _⟩ := hcomp_props compList[j] (List.getElem_mem j.2)
    rw [heq₁] at hxi; rw [heq₂] at hxj
    obtain ⟨_, h1w, _, hr1⟩ := Finset.mem_filter.mp hxi
    obtain ⟨_, h2w, _, hr2⟩ := Finset.mem_filter.mp hxj
    have heq_comp : compList[i] = compList[j] := by
      rw [heq₁, heq₂]; ext y
      simp only [offComp, Finset.mem_filter]
      constructor
      · rintro ⟨hyI, _, hy', hr⟩; exact ⟨hyI, h2w, hy', (hr2.trans hr1.symm).trans hr⟩
      · rintro ⟨hyI, _, hy', hr⟩; exact ⟨hyI, h1w, hy', (hr1.trans hr2.symm).trans hr⟩
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hcompList_nodup).mp heq_comp))
  have hstrict_port : ∀ K ∈ compList, ∀ {w : ℕ}, w ∈ InnerFlapVerts → K = offComp w →
      ∃ z ∈ (flapOfComp K).verts ∩ G0.verts, Γ_mid.InStrictInner C_B z := by
    intro K _ w hwI hK_eq
    obtain ⟨hw_lt, _, hw_nB, z, hz_nbr, hz_str⟩ := (hmem_IFV w).mp hwI
    obtain ⟨hzB, x_z, hx_z, hr_z, ha_z⟩ :=
      (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hz_nbr
    have hx_z_comp : x_z ∈ W_mid.compassVerts := by
      rcases ha_z with ⟨_, e, he, hdir⟩
      obtain ⟨_, rfl, h1, h2⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
      rcases hdir with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact h1'.symm ▸ h1
      · exact h2'.symm ▸ h2
    have hx_z_IFV : x_z ∈ InnerFlapVerts :=
      (hmem_IFV x_z).mpr ⟨hx_z.1, hx_z_comp, hx_z.2, z,
        (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) hx_z).mpr
          ⟨hzB, x_z, hx_z, SimpleGraph.Reachable.refl _, ha_z⟩, hz_str⟩
    have hx_z_K : x_z ∈ K := by
      rw [hK_eq]; exact Finset.mem_filter.mpr ⟨hx_z_IFV, ⟨hw_lt, hw_nB⟩, hx_z, hr_z⟩
    have hz_Γ' : z ∈ Γ'.verts := (hΓ'_verts z).mpr (Or.inr hz_str)
    have hxz_Bstar : Bstar.adj.Adj x_z z :=
      hcomp_to_Bstar x_z z ha_z hx_z_IFV (Finset.mem_union_left _ hz_Γ')
    exact ⟨z, Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz_Γ', x_z, hx_z_K, hxz_Bstar⟩), hz_Γ'⟩, hz_str⟩
  refine ⟨{
    G0 := G0
    flaps := flaps
    plane := Γ'
    outerCycle := C'
    G0_sub := ⟨fun v hv => hBstar_verts ▸ Finset.mem_union_left _ hv, fun _ _ h => h.1⟩
    flaps_sub := by
      intro F hF
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hF
      obtain ⟨_, _, _, hK_sub, _, _, _⟩ := hcomp_props K hK
      refine ⟨fun v hv => ?_, fun _ _ h => h.1⟩
      rcases Finset.mem_union.mp hv with hvK | hvN
      · exact hBstar_verts ▸ Finset.mem_union_right _ (hK_sub hvK)
      · exact hBstar_verts ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hvN).1
    verts_cover := by
      intro v hv
      rcases Finset.mem_union.mp (hBstar_verts ▸ hv) with hvΓ | hvI
      · exact Or.inl hvΓ
      · right
        have ⟨hv_lt, _, hv_nB, _, _, _⟩ := (hmem_IFV v).mp hvI
        have hK_mem : offComp v ∈ compList :=
          Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨v, hvI, rfl⟩)
        refine ⟨flapOfComp (offComp v), List.mem_map.mpr ⟨offComp v, hK_mem, rfl⟩,
          Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hvI, ⟨hv_lt, hv_nB⟩, ⟨hv_lt, hv_nB⟩, SimpleGraph.Reachable.refl _⟩)⟩
    edges_cover := by
      intro u v huv
      by_cases h0 : u ∈ Γ'.verts ∧ v ∈ Γ'.verts
      · exact Or.inl ⟨huv, h0.1, h0.2⟩
      · right
        have hcase : u ∈ InnerFlapVerts ∨ v ∈ InnerFlapVerts := by
          have ⟨huV, hvV⟩ := Bstar.adj_verts u v huv
          rcases Finset.mem_union.mp (hBstar_verts ▸ huV) with hu1 | hu2
          · rcases Finset.mem_union.mp (hBstar_verts ▸ hvV) with hv1 | hv2
            · exact (h0 ⟨hu1, hv1⟩).elim
            · exact Or.inr hv2
          · exact Or.inl hu2
        rcases hcase with huI | hvI
        · have ⟨hu_lt, _, hu_nB, _, _, _⟩ := (hmem_IFV u).mp huI
          have hK_mem : offComp u ∈ compList :=
            Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨u, huI, rfl⟩)
          have huK : u ∈ offComp u := Finset.mem_filter.mpr
            ⟨huI, ⟨hu_lt, hu_nB⟩, ⟨hu_lt, hu_nB⟩, SimpleGraph.Reachable.refl _⟩
          obtain ⟨_, _, _, _, _, hstep, _⟩ := hcomp_props (offComp u) hK_mem
          refine ⟨flapOfComp (offComp u), List.mem_map.mpr ⟨offComp u, hK_mem, rfl⟩, huv, ?_⟩
          by_cases hvΓ : v ∈ Γ'.verts
          · exact Or.inr (Or.inl ⟨huK, Finset.mem_filter.mpr ⟨hvΓ, u, huK, huv⟩⟩)
          · exact Or.inl ⟨huK, hstep u huK v huv hvΓ⟩
        · have ⟨hv_lt, _, hv_nB, _, _, _⟩ := (hmem_IFV v).mp hvI
          have hK_mem : offComp v ∈ compList :=
            Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨v, hvI, rfl⟩)
          have hvK : v ∈ offComp v := Finset.mem_filter.mpr
            ⟨hvI, ⟨hv_lt, hv_nB⟩, ⟨hv_lt, hv_nB⟩, SimpleGraph.Reachable.refl _⟩
          obtain ⟨_, _, _, _, _, hstep, _⟩ := hcomp_props (offComp v) hK_mem
          refine ⟨flapOfComp (offComp v), List.mem_map.mpr ⟨offComp v, hK_mem, rfl⟩, huv, ?_⟩
          by_cases huΓ : u ∈ Γ'.verts
          · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨huΓ, v, hvK, huv.symm⟩, hvK⟩)
          · exact Or.inl ⟨hstep v hvK u huv.symm huΓ, hvK⟩
    G0_flap_edge_disj := by
      intro F hF u v ⟨⟨_, huΓ, hvΓ⟩, hFadj⟩
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hF
      rcases hFadj with ⟨_, hc⟩
      obtain ⟨_, _, _, hK_sub, _, _, _⟩ := hcomp_props K hK
      rcases hc with ⟨huK, _⟩ | ⟨huK, _⟩ | ⟨_, hvK⟩
      · exact Finset.disjoint_left.mp hIFV_disj_Γ' (hK_sub huK) huΓ
      · exact Finset.disjoint_left.mp hIFV_disj_Γ' (hK_sub huK) huΓ
      · exact Finset.disjoint_left.mp hIFV_disj_Γ' (hK_sub hvK) hvΓ
    flaps_edge_disj := by
      intro i j hij u v ⟨h1, h2⟩
      have hi_len : i.1 < compList.length := by simpa [flaps] using i.2
      have hj_len : j.1 < compList.length := by simpa [flaps] using j.2
      have hfl_i : flaps[i] = flapOfComp compList[i.1] := by simp [flaps]
      have hfl_j : flaps[j] = flapOfComp compList[j.1] := by simp [flaps]
      rw [hfl_i] at h1; rw [hfl_j] at h2
      rcases h1 with ⟨_, hci⟩
      rcases h2 with ⟨_, hcj⟩
      have hne' : (⟨i.1, hi_len⟩ : Fin compList.length) ≠ ⟨j.1, hj_len⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      have hdj := hcomp_disj ⟨i.1, hi_len⟩ ⟨j.1, hj_len⟩ hne'
      obtain ⟨_, _, _, hKi_sub, _, _, _⟩ := hcomp_props compList[i.1] (List.getElem_mem hi_len)
      obtain ⟨_, _, _, hKj_sub, _, _, _⟩ := hcomp_props compList[j.1] (List.getElem_mem hj_len)
      rcases hci with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
        rcases hcj with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · exact Finset.disjoint_left.mp hdj hu1 hu2
      · exact Finset.disjoint_left.mp hdj hu1 hu2
      · exact Finset.disjoint_left.mp hdj hv1 hv2
      · exact Finset.disjoint_left.mp hdj hu1 hu2
      · exact Finset.disjoint_left.mp hdj hu1 hu2
      · exact Finset.disjoint_left.mp hIFV_disj_Γ' (hKi_sub hu1) (Finset.mem_filter.mp hu2).1
      · exact Finset.disjoint_left.mp hdj hv1 hv2
      · exact Finset.disjoint_left.mp hIFV_disj_Γ' (hKj_sub hu2) (Finset.mem_filter.mp hu1).1
      · exact Finset.disjoint_left.mp hdj hv1 hv2
    outerCycle_in_G0 := fun c hc => houter_in c hc
    G0_verts_eq := rfl
    G0_adj_le_plane := fun u v ⟨huv, hu, hv⟩ => hG0_adj_le u v huv hu hv
    outerCycle_bounds := hΓ'_bounds
    flap_attach_card := by
      intro F hF
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hF
      obtain ⟨w, hwI, _, _, _, _, hports⟩ := hcomp_props K hK
      have ⟨hw_lt, _, hw_nB, _, _, _⟩ := (hmem_IFV w).mp hwI
      have hlt4 := hB.2.2.1 w hw_lt hw_nB
      have hle := Finset.card_le_card hports
      wr_omega
    flap_attach_two := by
      intro F hF u v heq hne
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hF
      obtain ⟨w, hwI, hK_eq, _, _, _, hports⟩ := hcomp_props K hK
      have ⟨hw_lt, _, hw_nB, _, _, _⟩ := (hmem_IFV w).mp hwI
      have hu_nbr : u ∈ omittedCompNbrs W_mid.compassGraph B w :=
        hports u (show u ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)
      have hv_nbr : v ∈ omittedCompNbrs W_mid.compassGraph B w :=
        hports v (show v ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)
      obtain ⟨huB, x₁, hx₁, hr₁, ha₁⟩ :=
        (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hu_nbr
      obtain ⟨hvB, x₂, hx₂, hr₂, ha₂⟩ :=
        (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hv_nbr
      have huv_mid : Γ_mid.adj.Adj u v := by
        rw [hΓA]; exact ⟨hne, huB, hvB, Or.inr ⟨x₁, hx₁, x₂, hx₂, hr₁.symm.trans hr₂, ha₁, ha₂⟩⟩
      obtain ⟨z, hz_in_ports, hz_str⟩ := hstrict_port K hK hwI hK_eq
      rw [heq] at hz_in_ports
      have hstr : Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v := by
        rcases Finset.mem_insert.mp hz_in_ports with rfl | h'
        · exact Or.inl hz_str
        · exact Or.inr ((Finset.mem_singleton.mp h') ▸ hz_str)
      exact hΓ'_edge_in u v huv_mid hstr
    flap_attach_three := by
      intro F hF u v w' heq huv huw hvw
      obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hF
      obtain ⟨w, hwI, hK_eq, _, _, _, hports⟩ := hcomp_props K hK
      have ⟨hw_lt, _, hw_nB, _, _, _⟩ := (hmem_IFV w).mp hwI
      have hu_nbr : u ∈ omittedCompNbrs W_mid.compassGraph B w :=
        hports u (show u ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)
      have hv_nbr : v ∈ omittedCompNbrs W_mid.compassGraph B w :=
        hports v (show v ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)
      have hw'_nbr : w' ∈ omittedCompNbrs W_mid.compassGraph B w :=
        hports w' (show w' ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)
      have hpair : ∀ a b, a ≠ b → a ∈ omittedCompNbrs W_mid.compassGraph B w →
          b ∈ omittedCompNbrs W_mid.compassGraph B w → Γ_mid.adj.Adj a b := by
        intro a b hab ha hb
        obtain ⟨haB, x₁, hx₁, hr₁, ha₁⟩ :=
          (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp ha
        obtain ⟨hbB, x₂, hx₂, hr₂, ha₂⟩ :=
          (mem_omittedCompNbrs_iff (K := W_mid.compassGraph) ⟨hw_lt, hw_nB⟩).mp hb
        rw [hΓA]; exact ⟨hab, haB, hbB, Or.inr ⟨x₁, hx₁, x₂, hx₂, hr₁.symm.trans hr₂, ha₁, ha₂⟩⟩
      have huΓ : u ∈ Γ'.verts := (Finset.mem_inter.mp (show u ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)).2
      have hvΓ : v ∈ Γ'.verts := (Finset.mem_inter.mp (show v ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)).2
      have hw'Γ : w' ∈ Γ'.verts := (Finset.mem_inter.mp (show w' ∈ (flapOfComp K).verts ∩ G0.verts by rw [heq]; simp)).2
      have hnotO : ∀ a ∈ Γ'.verts, a ∉ W_mid.cornerList := fun a ha haO => by
        have ha_per : a ∈ W_mid.perimeterVerts := by
          simp only [Wall.cornerList, List.mem_cons, List.not_mem_nil, or_false] at haO
          rcases haO with rfl | rfl | rfl | rfl
          all_goals exact Or.inl ⟨_, elemWallCorner_mem_outerBoundary h2M h2M _, rfl⟩
        exact hperB_out a ha_per (hΓ'_sub_B ha) ((hΓ'_verts a).mp ha)
      have htri_mid : Γ_mid.HasFiniteTriangleFace u v w' :=
        hΓ_tri u v w' (hΓ'_sub_B huΓ) (hΓ'_sub_B hvΓ) (hΓ'_sub_B hw'Γ)
          (hnotO u huΓ) (hnotO v hvΓ) (hnotO w' hw'Γ)
          (hpair u v huv hu_nbr hv_nbr) (hpair v w' hvw hv_nbr hw'_nbr)
          (hpair w' u huw.symm hw'_nbr hu_nbr)
      obtain ⟨z, hz_in_ports, hz_str⟩ := hstrict_port K hK hwI hK_eq
      rw [heq] at hz_in_ports
      have hstr : Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v ∨ Γ_mid.InStrictInner C_B w' := by
        rcases Finset.mem_insert.mp hz_in_ports with rfl | h1
        · exact Or.inl hz_str
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl hz_str)
          · exact Or.inr (Or.inr ((Finset.mem_singleton.mp h2) ▸ hz_str))
      exact hΓ'_tri u v w' htri_mid hstr
    flaps_inter_G0 := by
      intro i j hij v hv
      have hi_len : i.1 < compList.length := by simpa [flaps] using i.2
      have hj_len : j.1 < compList.length := by simpa [flaps] using j.2
      have hfl_i : flaps[i] = flapOfComp compList[i.1] := by simp [flaps]
      have hfl_j : flaps[j] = flapOfComp compList[j.1] := by simp [flaps]
      obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
      rw [hfl_i] at hvi; rw [hfl_j] at hvj
      have hne' : (⟨i.1, hi_len⟩ : Fin compList.length) ≠ ⟨j.1, hj_len⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      rcases Finset.mem_union.mp hvi with h1 | h1
      · rcases Finset.mem_union.mp hvj with h2 | h2
        · exact (Finset.disjoint_left.mp (hcomp_disj ⟨i.1, hi_len⟩ ⟨j.1, hj_len⟩ hne') h1 h2).elim
        · exact (Finset.mem_filter.mp h2).1
      · exact (Finset.mem_filter.mp h1).1
  }, rfl, rfl, rfl, rfl⟩

/-- Core geometric step: from a flat `(2 * (2 * q + 8)) × (2 * (2 * q + 8))` wall `W_mid` in
`deleteVertsGraph (deleteVertsGraph H (Finset.range k)) Z` (`1 ≤ q`, `|Z| ≤ h.choose 2`),
construct an `FlpszInstance` `I` on `rootedGraphOfRange H hH.1 k hk` with apex set
`A = Finset.range k ∪ Z`, `t = max 1 (k + h.choose 2)`, `δ_star = topoDetailBound k δ`,
together with a `2q`-workspace `W_ws : Workspace I.D.plane (2 * q)` whose vertices all lie in
`(Finset.range H.n) \ A`. -/
private theorem flatWall_build_flpszInstance
    {H : Graph} (hH : H.IsSimple) {k δ h q : ℕ} (hk : k ≤ H.n) (hq : 1 ≤ q)
    {Z : Finset ℕ} (_hZ_lt : ∀ v ∈ Z, v < H.n) (hZ_card : Z.card ≤ h.choose 2)
    (W_mid : Wall (deleteVertsGraph (deleteVertsGraph H (Finset.range k)) Z)
      (2 * (2 * q + 8)) (2 * (2 * q + 8)))
    (hflat : W_mid.IsFlat) :
    ∃ (I : FlpszInstance) (W_ws : Workspace I.D.plane (2 * q)),
      I.G = rootedGraphOfRange H hH.1 k hk ∧
      I.A = Finset.range k ∪ Z ∧
      I.t = max 1 (k + h.choose 2) ∧
      I.δ_star = topoDetailBound k δ ∧
      W_ws.verts ⊆ Finset.range H.n \ (Finset.range k ∪ Z) := by
  classical
  let G_del := deleteVertsGraph H (Finset.range k)
  let G_mid := deleteVertsGraph G_del Z
  let A : Finset ℕ := Finset.range k ∪ Z
  let G_root : RootedGraph := rootedGraphOfRange H hH.1 k hk
  let G_delA : FinSimpleGraph := G_root.graph.deleteVerts A
  have hGdel_v : G_del.IsValid := fun e he => hH.1 e (List.mem_filter.mp he).1
  have hGmid_v : G_mid.IsValid := fun e he => hGdel_v e (List.mem_filter.mp he).1
  have hGmid_adj_iff : ∀ u v, G_mid.adj.Adj u v ↔ G_delA.adj.Adj u v := by
    intro u v
    constructor
    · rintro ⟨hne, e, he, hdir⟩
      obtain ⟨he1, hnotZ⟩ := List.mem_filter.mp he
      obtain ⟨he0, hnotK⟩ := List.mem_filter.mp he1
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnotZ hnotK
      have huA : u ∉ A := by
        simp only [A, Finset.mem_union, not_or]
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hnotK.1, hnotZ.1⟩
        · exact ⟨hnotK.2, hnotZ.2⟩
      have hvA : v ∉ A := by
        simp only [A, Finset.mem_union, not_or]
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hnotK.2, hnotZ.2⟩
        · exact ⟨hnotK.1, hnotZ.1⟩
      exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨⟨hne, e, he0, hdir⟩, huA, hvA⟩
    · intro hadj
      obtain ⟨⟨hne, e, he0, hdir⟩, huA, hvA⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp hadj
      refine ⟨hne, e, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he0, ?_⟩, ?_⟩, hdir⟩
      · simp only [A, Finset.mem_union, not_or] at huA hvA
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huA.1, hvA.1]
      · simp only [A, Finset.mem_union, not_or] at huA hvA
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huA.2, hvA.2]
  have hM : 4 ≤ 2 * q + 8 := by wr_omega
  have h2M : 2 ≤ 2 * (2 * q + 8) := by wr_omega
  have hcomp_notA : ∀ x ∈ W_mid.compassVerts, x ∉ A := by
    intro x hx hxA
    rcases hx with hxP | ⟨_, _, u, hu_in, hreach⟩
    · obtain ⟨y, hxy⟩ := wall_verts_has_adj h2M h2M W_mid (W_mid.perimeterVerts_subset_verts h2M h2M hxP)
      exact (FinSimpleGraph.deleteVerts_adj_iff.mp ((hGmid_adj_iff x y).mp hxy)).2.1 hxA
    · rcases Relation.ReflTransGen.cases_tail hreach with hxu | ⟨w, _, hw_step⟩
      · subst hxu
        obtain ⟨y, hxy⟩ := wall_verts_has_adj h2M h2M W_mid hu_in.1
        exact (FinSimpleGraph.deleteVerts_adj_iff.mp ((hGmid_adj_iff x y).mp hxy)).2.1 hxA
      · exact (FinSimpleGraph.deleteVerts_adj_iff.mp ((hGmid_adj_iff w x).mp hw_step.2.2.2.2)).2.2 hxA
  have hcomp_lt : ∀ x ∈ W_mid.compassVerts, x < H.n := by
    intro x hx
    rcases hx with hxP | ⟨hxlt, _⟩
    · exact W_mid.verts_lt (W_mid.perimeterVerts_subset_verts h2M h2M hxP)
    · exact hxlt
  have hcomp_in_delA : ∀ x ∈ W_mid.compassVerts, x ∈ G_delA.verts := fun x hx =>
    FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨Finset.mem_range.mpr (hcomp_lt x hx), hcomp_notA x hx⟩
  -- Step 1: 4-linked bag `B` of `W_mid.compassSociety` + `PlaneGraph` `Γ_mid`.
  have hS_valid : W_mid.compassSociety.IsValid := W_mid.compassSociety_isValid hGmid_v h2M h2M
  have hΩ_sub : W_mid.cornerList.toFinset ⊆ Finset.range W_mid.compassGraph.n := fun v hv =>
    Finset.mem_range.mpr (hS_valid.2.2 v (List.mem_toFinset.mp hv))
  obtain ⟨B, hB⟩ := lemma_8_2_a hS_valid.1 hΩ_sub (by wr_omega : 1 ≤ 4)
  have hB_in_comp : ∀ v ∈ B, v ∈ W_mid.compassVerts := by
    intro v hv
    obtain ⟨P, _⟩ := hB.2.2.2 {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
    have hP0 := P ⟨0, by simp⟩
    have hstart : hP0.start = v := Finset.mem_singleton.mp hP0.start_mem
    have hfin : hP0.finish ∈ W_mid.cornerList := List.mem_toFinset.mp hP0.finish_mem
    have hstep_comp : ∀ {a b : ℕ} (w : W_mid.compassGraph.adj.Walk a b),
        b ∈ W_mid.cornerList → a ∈ W_mid.compassVerts := by
      intro a b w hb
      cases w with
      | nil =>
        simp only [Wall.cornerList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        all_goals exact W_mid.verts_subset_compassVerts (Or.inl ⟨_, elemWallCorner_mem_verts h2M h2M _, rfl⟩)
      | cons hadj _ =>
        rcases hadj with ⟨_, e, he, hdir⟩
        obtain ⟨_, rfl, h1, h2⟩ := (W_mid.compassGraph_edge_mem_iff e).mp he
        rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1
        · exact h2
    exact hstart ▸ hstep_comp hP0.walk hfin
  have hnc : ¬ W_mid.compassSociety.HasProperCross := by
    rcases hflat with ⟨R, hR, hord⟩
    exact hord.not_hasProperCross hR
  obtain ⟨D_ext⟩ := torso_exteriorDiskDrawing hS_valid (by simp [Wall.compassSociety, Wall.cornerList]) hB hnc
  let Γ_mid : PlaneGraph := D_ext.toPlaneGraph
  have hΓV : Γ_mid.verts = B := D_ext.toPlaneGraph_verts
  have hΓA : Γ_mid.adj = setTorso W_mid.compassGraph B := D_ext.toPlaneGraph_adj
  have hΓO : ∀ v, Γ_mid.OnOuterFace v ↔ v ∈ W_mid.cornerList := D_ext.toPlaneGraph_onOuterFace
  have hΓ_tri : ∀ a b c : ℕ, a ∈ B → b ∈ B → c ∈ B →
      a ∉ W_mid.cornerList → b ∉ W_mid.cornerList → c ∉ W_mid.cornerList →
      Γ_mid.adj.Adj a b → Γ_mid.adj.Adj b c → Γ_mid.adj.Adj c a →
      Γ_mid.HasFiniteTriangleFace a b c := by
    intro a b c ha hb hc haO hbO hcO hab hbc hca
    have h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U W_mid.compassSociety.sites.toFinset →
        4 ≤ (simpleNbrs (setTorso W_mid.compassSociety.graph B) B U).card := by
      intro U hUne hUB hUΩ
      have hcard := lemma_8_2_c hS_valid.1 hB.1 hB.2.1 hB.2.2.2 hUne hUB hUΩ
      have hcard_eq : (torsoNbrs W_mid.compassSociety.graph B U).card =
          (simpleNbrs (setTorso W_mid.compassSociety.graph B) B U).card := by
        congr 1
      rw [hcard_eq] at hcard; exact hcard
    exact D_ext.toPlaneGraph_hasFiniteTriangleFace h4 ha hb hc haO hbO hcO
      (hΓA ▸ hab) (hΓA ▸ hbc) (hΓA ▸ hca)
  -- Step 2: `(2q + 8) × (2q + 8)` `GridPartition` `GP` on `Γ_mid` and separating cycle `C_B`.
  obtain ⟨GP, hGP_cov, hGP_per_in, hGP_per_out⟩ :=
    gridPartition_of_wall_linkedBag hGmid_v hM W_mid hB Γ_mid hΓV hΓA hΓO
  let r1 : Fin (2 * q + 8) := ⟨1, by wr_omega⟩
  let r2 : Fin (2 * q + 8) := ⟨2 * q + 6, by wr_omega⟩
  obtain ⟨C_B, hC_B_real, _, _, hC_B_hit, _, hC_B_in, hC_B_out, _⟩ :=
    GP.exists_rectCycle_separates r1 r2 r1 r2
      (show 0 < 1 by wr_omega) (show 1 + 2 ≤ 2 * q + 6 by wr_omega) (show 2 * q + 6 + 1 < 2 * q + 8 by wr_omega)
      (show 0 < 1 by wr_omega) (show 1 + 2 ≤ 2 * q + 6 by wr_omega) (show 2 * q + 6 + 1 < 2 * q + 8 by wr_omega)
  have hperB_out : ∀ v ∈ W_mid.perimeterVerts, v ∈ B → ¬ Γ_mid.InClosedInner C_B v := by
    intro v hv_per hvB
    obtain ⟨r, c, hring, hv_cell⟩ := hGP_per_in v hv_per hvB
    exact hC_B_out r c (show r.1 < 1 ∨ 2 * q + 6 < r.1 ∨ c.1 < 1 ∨ 2 * q + 6 < c.1 by
      rcases hring with h | h | h | h <;> wr_omega) v hv_cell
  have hper_out_nbr : ∀ w ∈ W_mid.perimeterVerts, w ∉ B →
      ∃ b, b ∈ omittedCompNbrs W_mid.compassGraph B w ∧ ¬ Γ_mid.InClosedInner C_B b := by
    intro w hw_per hw_nB
    obtain ⟨r, c, hring, b, hb_cell, hb_nbr⟩ := hGP_per_out w hw_per hw_nB
    exact ⟨b, hb_nbr, hC_B_out r c (show r.1 < 1 ∨ 2 * q + 6 < r.1 ∨ c.1 < 1 ∨ 2 * q + 6 < c.1 by
      rcases hring with h | h | h | h <;> wr_omega) b hb_cell⟩
  -- Step 3: Restrict `Γ_mid` to `C_B` via `restrictToCycle_triangles`.
  obtain ⟨Γ', C', hΓ'_verts, hΓ'_sub, hΓ'_edge_in, hΓ'_outer, hΓ'_bounds, hΓ'_onC, _, hΓ'_tri⟩ :=
    Γ_mid.restrictToCycle_triangles hC_B_real
  have hΓ'_sub_B : Γ'.verts ⊆ B := fun v hv => hΓV ▸ hΓ'_sub.1 hv
  -- Steps 4–6: Build `(A', B')`, `Bstar`, and `D : CFlatDecomp Bstar`.
  obtain ⟨InnerFlapVerts, A', B', Bstar, hsep, hBstarV, hB'V, hIFV_disj, hB'_le,
    hextra_onC, hsep_inter, hmem_IFV, hG0_le, hIFV_comp, hcomp_Bstar, houter_in, hlift_edge⟩ :=
    build_sep_and_Bstar hGmid_v hq W_mid hGmid_adj_iff hB_in_comp hcomp_in_delA Γ_mid hΓV hΓA
      C_B hC_B_real hperB_out hper_out_nbr Γ' C' hΓ'_verts hΓ'_sub.1 hΓ'_edge_in hΓ'_bounds hΓ'_onC
  obtain ⟨D, hD_nmap_init, hD_out_init, hD_cyc_init, hD_G0V_init⟩ :=
    build_cFlatDecomp_on_Bstar hq W_mid hB Γ_mid hΓV hΓA hΓ_tri C_B hperB_out Γ' C'
      hΓ'_verts hΓ'_sub.1 hΓ'_edge_in hΓ'_bounds hΓ'_tri (hBstarV.trans hB'V)
      hIFV_disj hmem_IFV hG0_le hIFV_comp hcomp_Bstar houter_in
  -- Step 7: Normalize `D` via `CFlatDecomp.exists_normalized` and assemble `I : FlpszInstance`.
  obtain ⟨D_norm, hD_norm, hD_G0V, hD_nmap, hD_out, hD_cyc, _⟩ := D.exists_normalized
  rw [hD_G0V_init] at hD_G0V
  rw [hD_nmap_init] at hD_nmap
  rw [hD_out_init] at hD_out
  rw [hD_cyc_init] at hD_cyc
  have hD_planeV : D_norm.plane.verts = Γ'.verts := by rw [← D_norm.G0_verts_eq, hD_G0V]
  have hlab_val : ∀ (M₁ M₂ : NodeMap), M₁ = M₂ → ∀ (a : Fin M₁.F) (b : Fin M₂.F), a.1 = b.1 →
      M₁.lab a = M₂.lab b := by
    intro M₁ M₂ hM a b hab; subst hM; cases Fin.ext hab; rfl
  have hval_getElem : ∀ {n₁ n₂ : ℕ} {l₁ : List (Fin n₁)} {l₂ : List (Fin n₂)},
      l₁.map Fin.val = l₂.map Fin.val → ∀ (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
      (l₁[i]'h1).1 = (l₂[i]'h2).1 := by
    intro n₁ n₂ l₁ l₂ h i h1 h2
    have hget := congrArg (fun l => l[i]?) h
    simp [h1, h2] at hget
    exact hget
  have hD_onC_iff : ∀ v, D_norm.plane.OnCycleVert D_norm.outerCycle v ↔ Γ_mid.OnCycleVert C_B v := by
    intro v
    rw [← hΓ'_onC v]
    have hlen : D_norm.outerCycle.length = C'.length := by
      have := congrArg List.length hD_cyc; simpa using this
    constructor
    · rintro ⟨c', hc', hlab'⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hval := hval_getElem hD_cyc idx hidx (hlen ▸ hidx)
      exact ⟨C'[idx]'(hlen ▸ hidx), List.getElem_mem _,
        (hlab_val _ _ hD_nmap _ _ hval).symm.trans hlab'⟩
    · rintro ⟨c, hc, hlab⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hval := hval_getElem hD_cyc idx (hlen.symm ▸ hidx) hidx
      exact ⟨D_norm.outerCycle[idx]'(hlen.symm ▸ hidx), List.getElem_mem _,
        (hlab_val _ _ hD_nmap _ _ hval).trans hlab⟩
  have hD_outer_iff : ∀ v, D_norm.plane.OnOuterFace v ↔ Γ_mid.OnCycleVert C_B v := by
    intro v
    rw [← hD_onC_iff v]
    constructor
    · rintro ⟨x, hsf, hlab⟩
      have honC : D_norm.plane.map.toMap.OnCycle D_norm.outerCycle x :=
        D_norm.outerCycle_bounds.2 x hsf
      rcases honC with ⟨c, hc, hse⟩
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hM_norm := D_norm.plane.map_valid.1.1
      rcases (D_norm.plane.map.toMap.sameEdge_iff hM_norm).mp hse with h | h | h | h
      · exact ⟨D_norm.outerCycle[i]'hi, List.getElem_mem hi, h ▸ hlab⟩
      · exact ⟨D_norm.outerCycle[(i + 1) % D_norm.outerCycle.length]'(Nat.mod_lt _ D_norm.outerCycle_bounds.1.1.1),
          List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex D_norm.plane.map_valid.1
            (D_norm.outerCycle_bounds.1.1.2.2.2 ⟨i, hi⟩).symm).trans (h ▸ hlab)⟩
      · exact ⟨D_norm.outerCycle[i]'hi, List.getElem_mem hi,
          (D_norm.plane.map_valid.1.2.1 _).2.symm.trans (h ▸ hlab)⟩
      · have ht02 : D_norm.plane.map.toMap.SameVertex
            (D_norm.plane.map.t0 (D_norm.outerCycle[i]'hi))
            (D_norm.plane.map.t0 (D_norm.plane.map.t2 (D_norm.outerCycle[i]'hi))) := by
          rw [hM_norm.t0_t2]; exact D_norm.plane.map.toMap.sameVertex_t2 _
        exact ⟨D_norm.outerCycle[(i + 1) % D_norm.outerCycle.length]'(Nat.mod_lt _ D_norm.outerCycle_bounds.1.1.1),
          List.getElem_mem _,
          (NodeMap.IsValid.lab_eq_of_sameVertex D_norm.plane.map_valid.1
            ((D_norm.outerCycle_bounds.1.1.2.2.2 ⟨i, hi⟩).symm.trans ht02)).trans (h ▸ hlab)⟩
    · intro hv
      have hv_out' : Γ'.OnOuterFace v := (hΓ'_outer v).mpr ((hD_onC_iff v).mp hv)
      rcases hv_out' with ⟨x, hsf, hlab⟩
      have hsame : ∀ (M₁ M₂ : NodeMap) (hM : M₁ = M₂) (f₁ : Fin M₁.F) (f₂ : Fin M₂.F), f₁.1 = f₂.1 →
          ∀ y : Fin M₂.F, M₂.toMap.SameFace f₂ y → M₂.lab y = some v →
          ∃ z : Fin M₁.F, M₁.toMap.SameFace f₁ z ∧ M₁.lab z = some v := by
        intro M₁ M₂ hM f₁ f₂ hf y hy hly; subst hM; cases Fin.ext hf; exact ⟨y, hy, hly⟩
      exact hsame _ _ hD_nmap D_norm.plane.outerFace Γ'.outerFace hD_out x hsf hlab
  let I : FlpszInstance :=
    { G := G_root
      A := A
      t := max 1 (k + h.choose 2)
      δ_star := topoDetailBound k δ
      A_card := le_trans (Finset.card_union_le _ _) (by rw [Finset.card_range]; wr_omega)
      A' := A'
      B' := B'
      Bstar := Bstar
      D := D_norm
      sep := hsep
      Bstar_verts := hBstarV
      B'_adj_le := hB'_le
      extra_in_C := fun u v hst hnot =>
        let ⟨hu, hv⟩ := hextra_onC u v hst hnot
        ⟨(hD_onC_iff u).mpr hu, (hD_onC_iff v).mpr hv⟩
      sep_eq_C := fun v => (hsep_inter v).trans (hD_onC_iff v).symm
      norm := hD_norm }
  -- Step 8: Every `Γ_mid`-edge touching `Γ_mid.InStrictInner C_B` survives in `D_norm.plane.adj`.
  have hnorm_pres := cFlatDecomp_normalized_preserves_edges D_norm hD_norm
  have hind_cast : ∀ (S₁ S₂ : Finset ℕ) (hS : S₁ = S₂) {u v : ℕ}
      {hu : u ∈ Bstar.verts \ S₁} {hv : v ∈ Bstar.verts \ S₁},
      (Bstar.adj.induce ((Bstar.verts \ S₁ : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      (Bstar.adj.induce ((Bstar.verts \ S₂ : Finset ℕ) : Set ℕ)).Reachable
        ⟨u, hS ▸ hu⟩ ⟨v, hS ▸ hv⟩ := by
    intro S₁ S₂ hS _ _ _ _ hr; subst hS; exact hr
  have hΓmid_to_Dnorm : ∀ u v, Γ_mid.adj.Adj u v →
      (Γ_mid.InStrictInner C_B u ∨ Γ_mid.InStrictInner C_B v) →
      D_norm.plane.adj.Adj u v := by
    intro u v huv hstr
    obtain ⟨huΓ, hvΓ, hcase⟩ := hlift_edge u v huv hstr
    rcases hcase with hBstar_uv | ⟨w₁, w₂, hw₁, hw₂, hreach, huw₁, hw₂v⟩
    · exact hnorm_pres.1 u v hBstar_uv (hD_G0V.symm ▸ huΓ) (hD_G0V.symm ▸ hvΓ)
    · have hreach' := hind_cast _ _ hD_G0V.symm hreach
      exact hnorm_pres.2 u v huv.ne (hD_G0V.symm ▸ huΓ) (hD_G0V.symm ▸ hvΓ) w₁ w₂
        (hD_G0V.symm ▸ hw₁) (hD_G0V.symm ▸ hw₂) hreach' huw₁ hw₂v
  -- Step 9: Invoke `build_workspace_from_rectCycle` on `D_norm.plane`!
  have hv_cyc_ex : ∃ v ∈ GP.cell ⟨1, by wr_omega⟩ ⟨2, by wr_omega⟩, Γ_mid.OnCycleVert C_B v := by
    have h12 : (⟨1, by wr_omega⟩, ⟨2, by wr_omega⟩) ∈
        rectPerim r1 r2 r1 r2 (show 1 < 2 * q + 6 by wr_omega) (show 1 < 2 * q + 6 by wr_omega) :=
      ((GridPartition.rectPerim_props r1 r2 r1 r2 (show 1 < 2 * q + 6 by wr_omega)
        (show 1 < 2 * q + 6 by wr_omega)).2.2.1 _).mpr (Or.inl ⟨rfl, show 1 ≤ 2 by wr_omega, show 2 ≤ 2 * q + 6 by wr_omega⟩)
    exact hC_B_hit _ h12
  obtain ⟨W_ws⟩ := build_workspace_from_rectCycle hq GP hGP_cov C_B hC_B_real hv_cyc_ex hC_B_in
    hC_B_out D_norm.outerCycle D_norm.outerCycle_bounds
    (fun c hc => let ⟨u, v, hu, hv, hG0⟩ := D_norm.outerCycle_in_G0 c hc; ⟨u, v, hu, hv, D_norm.G0_adj_le_plane hG0⟩)
    (fun v => by rw [hD_planeV, hΓ'_verts]) hD_onC_iff hD_outer_iff hΓmid_to_Dnorm
  refine ⟨I, W_ws, rfl, rfl, rfl, rfl, ?_⟩
  intro v hv
  have hv_B : v ∈ B := hΓ'_sub_B (hD_planeV ▸ W_ws.verts_sub hv)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hcomp_lt v (hB_in_comp v hv_B)),
    hcomp_notA v (hB_in_comp v hv_B)⟩

/-! ## Section 5: Treewidth bound for `K_h`-minor-free minimal folio preservers -/

private theorem exists_irrelevant_of_flpsz (I : FlpszInstance) {q : ℕ}
    (hq : q = FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t)
    (W_ws : Workspace I.D.plane (2 * q))
    (ht1 : 1 ≤ I.t) (hδ1 : 1 ≤ I.δ_star) (hR : I.G.roots.card ≤ I.δ_star) :
    ∃ v_irr ∈ W_ws.verts,
      ∀ H_top : RootedGraph, InDeltaFolio I.δ_star I.G H_top →
        Nonempty (RootedTopoMinor H_top (I.G.deleteVerts {v_irr})) := by
  subst hq
  let S₁ : FolioSolution I := fun _ hH_top => Classical.choice hH_top.2
  obtain ⟨s, hstamp, S, hS⟩ := I.lemma_13_4_folioApex_GM22 W_ws ht1 hδ1 hR S₁
  have hlam_ge : 2 * FlpszInstance.flpszEta GraphMinor.GM22.hBound I.δ_star I.t + 3 ≤
      FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t := le_max_right _ _
  have hμ_ge : 2 ≤ FlpszInstance.flpszMu I.δ_star I.t := by
    unfold FlpszInstance.flpszMu
    have hpow_pos : 1 ≤ 2 ^ (13 * I.δ_star ^ 2) := Nat.one_le_pow _ _ (by wr_omega)
    have := Nat.mul_le_mul hpow_pos ht1
    wr_omega
  have hlam_pos : 0 < FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t := by wr_omega
  have hs1 : 1 ≤ s := hstamp.1
  have hs_ub : s + FlpszInstance.flpszMu I.δ_star I.t - 1 ≤
      FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t /
        FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t := hstamp.2.1
  have hℓ_lt : FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * s <
      FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t := by
    have h1 : FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * (s + 1) ≤
        FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t *
          (FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t /
            FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h2 := Nat.mul_div_le (FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t)
      (FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t)
    wr_nlinarith
  let r' : Fin (2 * FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t) :=
    ⟨FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t - 1 -
      FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * s, by wr_omega⟩
  obtain ⟨v_irr, hv_irr_cell⟩ := W_ws.cell_nonempty r' r'
  refine ⟨v_irr, W_ws.cell_sub_verts r' r' hv_irr_cell, fun H_top hH_top => ?_⟩
  let M := S H_top hH_top
  have hv_not_real : v_irr ∉ M.realization.verts := by
    intro hv_in
    have havoid := (hS H_top hH_top).1 v_irr hv_in
      (FlpszInstance.flpszLambda GraphMinor.GM22.hBound I.δ_star I.t * s)
      (by wr_omega) (by wr_omega) r' r'
      ⟨hℓ_lt, Or.inl ⟨rfl, le_rfl, by dsimp only [r']; wr_omega⟩⟩
      (by unfold Workspace.frameSide; dsimp only [r']; simp)
    exact havoid hv_irr_cell
  exact ⟨rootedTopoMinor_deleteVert_of_not_mem_realization M hv_not_real⟩

public section

/-- **Part D of `[KPS, Lemma 6.13]`**: every vertex-minimal simple `(Finset.range k, δ)`-folio
preserver `H` (`k ≤ H.n`) that excludes a `K_h` minor (`2 ≤ h`) admits a tree decomposition of
width at most `preserverTwBound h k δ`. -/
theorem minimalPreserver_exists_treeDecomp {G₀ H : Graph} {h k δ : ℕ}
    (hh : 2 ≤ h) (hmin : IsMinimalPreserver G₀ k δ H)
    (hnoKh : ¬ (Wall.completeGraph h).HasMinor H) :
    ∃ D : TreeDecomp, D.IsTreeDecomposition H ∧ D.WidthAtMost (preserverTwBound h k δ) := by
  have hH_simple : H.IsSimple := hmin.1.1
  have hk_le : k ≤ H.n := hmin.1.2.1
  let δ_star := topoDetailBound k δ
  let t_apex := max 1 (k + h.choose 2)
  let q := FlpszInstance.flpszQ GraphMinor.GM22.hBound δ_star t_apex
  let h_mid := 2 * (2 * q + 8)
  let Q := claim13AHeight h h_mid
  let G_del := deleteVertsGraph H (Finset.range k)
  have hGdel_v : G_del.IsValid := fun e he => hH_simple.1 e (List.mem_filter.mp he).1
  have hQ2 : 2 ≤ Q := le_trans (by wr_omega) (claim13AHeight_ge_three h h_mid)
  have hno_wall : ¬ Nonempty (Wall G_del Q Q) := by
    rintro ⟨W_big⟩
    have hnoKh_del : ¬ (Wall.completeGraph h).HasMinor G_del :=
      fun hmin_del => hnoKh (hasMinor_of_deleteVertsGraph hmin_del)
    have hh_mid3 : 3 ≤ h_mid := by dsimp [h_mid]; wr_omega
    obtain ⟨Z, W_sub, hdisjZ, hZ_lt, hZ_card, _, _, hflat_sub, _, _⟩ :=
      claim_13_A hGdel_v hh_mid3 hnoKh_del W_big
    have hh2_pos : 0 < h ^ 2 := by wr_nlinarith
    let a₀ : Fin (h ^ 2) := ⟨0, hh2_pos⟩
    let W_mid := (W_sub a₀).toDeleteVerts (hdisjZ a₀)
    have hq_pos : 1 ≤ q := by
      dsimp only [q, FlpszInstance.flpszQ]
      have hlam_pos : 1 ≤ FlpszInstance.flpszLambda GraphMinor.GM22.hBound δ_star t_apex := by
        unfold FlpszInstance.flpszLambda; exact le_trans (by wr_omega) (le_max_left _ _)
      have hmu_pos : 1 ≤ FlpszInstance.flpszMu δ_star t_apex := by unfold FlpszInstance.flpszMu; wr_omega
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by wr_omega) (by wr_omega))
    obtain ⟨I, W_ws, hIG, hIA, hIt, hIδ, hW_sub⟩ :=
      flatWall_build_flpszInstance hH_simple hk_le hq_pos hZ_lt hZ_card W_mid (hflat_sub a₀)
    have hq_eq : q = FlpszInstance.flpszQ GraphMinor.GM22.hBound I.δ_star I.t := by rw [hIδ, hIt]
    have ht1 : 1 ≤ I.t := by rw [hIt]; exact le_max_left 1 _
    have hδ1 : 1 ≤ I.δ_star := by rw [hIδ]; exact one_le_topoDetailBound k δ
    have hR : I.G.roots.card ≤ I.δ_star := by
      rw [hIG, hIδ]; simp only [rootedGraphOfRange, Finset.card_range]
      exact le_topoDetailBound k δ
    obtain ⟨v_irr, hv_irr_verts, hv_irr_folio⟩ :=
      exists_irrelevant_of_flpsz I hq_eq W_ws ht1 hδ1 hR
    have hv_irr_sd := hW_sub hv_irr_verts
    have hv_irr_lt : v_irr < H.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hv_irr_sd).1
    have hv_irr_ge : k ≤ v_irr := by
      have hnotA := (Finset.mem_sdiff.mp hv_irr_sd).2
      have hnotK : v_irr ∉ Finset.range k := fun h => hnotA (Finset.mem_union_left _ h)
      rw [Finset.mem_range] at hnotK; wr_omega
    have hfolio_del : ∀ H_top : RootedGraph,
        InDeltaFolio (topoDetailBound k δ) (rootedGraphOfRange H hH_simple.1 k hk_le) H_top →
        Nonempty (RootedTopoMinor H_top ((rootedGraphOfRange H hH_simple.1 k hk_le).deleteVerts {v_irr})) := by
      intro H_top hH_top
      have hH_top_I : InDeltaFolio I.δ_star I.G H_top := by rwa [hIδ, hIG]
      obtain ⟨hM_del⟩ := hv_irr_folio H_top hH_top_I
      exact ⟨hIG ▸ hM_del⟩
    have hpres_del : PreservesRange H k δ (deleteVertReindex H v_irr) :=
      rowModel_deleteVert_of_deltaFolio_eq hH_simple.1 hk_le hv_irr_ge hv_irr_lt hfolio_del
    have hpres_G0 : PreservesRange G₀ k δ (deleteVertReindex H v_irr) :=
      ⟨hpres_del.1, hpres_del.2.1,
        fun i hi j hj => (hpres_del.2.2.1 i hi j hj).trans (hmin.1.2.2.1 i hi j hj),
        hpres_del.2.2.2.trans hmin.1.2.2.2⟩
    have hle := hmin.2 (deleteVertReindex H v_irr) hpres_G0
    rw [deleteVertReindex_n hv_irr_lt] at hle
    wr_omega
  obtain ⟨D_del, hD_del, hw_del⟩ := exists_treeDecomp_of_not_wall hQ2 hGdel_v hno_wall
  exact addRangeToTreeDecomp_valid hH_simple.1 hk_le hD_del hw_del

end

end MinorDecomp
