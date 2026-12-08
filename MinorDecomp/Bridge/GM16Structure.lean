module

public import MinorDecomp.Folio.StructureTheorem
public import MinorDecomp.Bridge.GM16Explicit
import MinorDecomp.Bridge.OutgrowthAlmostEmbedding
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Wram.FastArithHook

/-!
# Proof of the global structure theorem (`[KTW, Theorem 16.3]`) from `GraphMinor`

This file proves `KTWTheorem163Statement gm16Adh gm16Apex gm16Genus gm16Vortices gm16BagOrder`
(`MinorDecomp/Folio/StructureTheorem.lean`) with no hypothesis, using Bridge B1:

1. Convert any finite simple `J : MinorDecomp.Graph` to `simpleToGMGraph J : _root_.Graph ℕ (Sym2 ℕ)`.
2. Transfer `GraphMinor.IsIsoMinor (GM16.completeGraph h₀) (simpleToGMGraph J)` to
   `(MinorDecomp.completeGraph h).HasMinor J` for any `h ≤ h₀`.
3. Apply upstream `GM16.theorem_1_3_treeDecomp_explicit` at `h₀ = max 5 h` to obtain a
   bounded-adhesion `IsGraphTreeDecomposition` of `liftEdgeInl (simpleToGMGraph J)`.
4. Convert the `GraphMinor` tree decomposition to a `MinorDecomp.TreeDecomp` (handling `J.n = 0`
   via a single empty bag), obtain each bag's clique-filled torso via upstream
   `GM16.exists_cliqueFilledTorso_of_treeDecomposition` matching `D.torso J t`, transport the
   surface outgrowth to `SurfaceModel a b 0`, and apply `exists_almostEmbedding_of_isOutgrowthByRings`
   (or a trivial sphere embedding on small bags) to produce literal `MinorDecomp.AlmostEmbedding`s.
-/

namespace MinorDecomp

open Set GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM16
open scoped _root_.Graph

/-! ## 1. Converting `MinorDecomp.Graph` to `_root_.Graph ℕ (Sym2 ℕ)` -/

private def simpleToGMGraph (J : Graph) : _root_.Graph ℕ (Sym2 ℕ) where
  vertexSet := {v : ℕ | v < J.n}
  edgeSet := {e : Sym2 ℕ | ∃ u v : ℕ, u < J.n ∧ v < J.n ∧ J.adj.Adj u v ∧ e = s(u, v)}
  IsLink e u v := u < J.n ∧ v < J.n ∧ J.adj.Adj u v ∧ e = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ ⟨hu, hv, hadj, he⟩ => ⟨hv, hu, hadj.symm, he.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    have heq : s(_, _) = s(_, _) := h1.2.2.2.symm.trans h2.2.2.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ h := h.1

private theorem simpleToGMGraph_finite_V (J : Graph) : V(simpleToGMGraph J).Finite := by
  have hEq : V(simpleToGMGraph J) = (Finset.range J.n : Set ℕ) := by
    ext v; simp [simpleToGMGraph]
  rw [hEq]; exact Finset.finite_toSet _

private theorem simpleToGMGraph_finite_E (J : Graph) : E(simpleToGMGraph J).Finite := by
  refine ((Finset.range J.n ×ˢ Finset.range J.n).image fun p : ℕ × ℕ => s(p.1, p.2)).finite_toSet.subset ?_
  rintro e ⟨u, v, hu, hv, _, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-! ## 2. Vertex and edge counts of `GM16.completeGraph n` -/

private theorem card_lt_pairs (n : ℕ) :
    ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.1 < p.2.1).card =
      n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
            fun p => p.1.1 < p.2.1) =
        (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            fun p => p.1.1 < p.2.1).image fun p => (Fin.castSucc p.1, Fin.castSucc p.2)) ∪
        ((Finset.univ : Finset (Fin n)).image fun i => (Fin.castSucc i, Fin.last n)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hlt
        by_cases hb : b.1 < n
        · left
          refine ⟨(⟨a.1, by omega⟩, ⟨b.1, hb⟩), by simpa using hlt, ?_, ?_⟩ <;>
            exact Fin.ext rfl
        · right
          have hbn : b = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          exact ⟨⟨a.1, by omega⟩, Fin.ext rfl, hbn.symm⟩
      · rintro (⟨⟨x, y⟩, hxy, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
        · exact hxy
        · exact x.2
    have hdisj : Disjoint
        (((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
            fun p => p.1.1 < p.2.1).image fun p => (Fin.castSucc p.1, Fin.castSucc p.2))
        ((Finset.univ : Finset (Fin n)).image fun i => (Fin.castSucc i, Fin.last n)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨⟨_, y⟩, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      have h2 := congrArg (fun q : Fin (n + 1) × Fin (n + 1) => q.2.1) heq
      simp [Fin.last] at h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castSucc_injective _ h.1) (Fin.castSucc_injective _ h.2)),
      Finset.card_image_of_injective _ (fun i j h => by
        simp only [Prod.mk.injEq] at h
        exact Fin.castSucc_injective _ h.1),
      ih, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ m =>
      have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      have hdiv : ((m + 1) * m + 2 * (m + 1)) / 2 = (m + 1) * m / 2 + (m + 1) := by
        rw [Nat.add_mul_div_left _ _ (by omega)]
      simpa [Nat.add_sub_cancel] using hdiv.symm.trans (congrArg (· / 2) hmul.symm)

private theorem gm16CompleteGraph_ncard_V (n : ℕ) : V(GM16.completeGraph n).ncard ≤ n := by
  change (Set.univ : Set (Fin n)).ncard ≤ n
  rw [Set.ncard_univ, Nat.card_fin]

private theorem gm16CompleteGraph_ncard_E (n : ℕ) :
    E(GM16.completeGraph n).ncard ≤ n * (n - 1) / 2 := by
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1.1 < p.2.1
  have hsub : E(GM16.completeGraph n) ⊆ ((S.image fun p => s(p.1, p.2)) : Set (Sym2 (Fin n))) := by
    rintro e ⟨x, y, hne, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_image, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨(x, y), hlt, rfl⟩
    · exact ⟨(y, x), hgt, Sym2.eq_swap⟩
  calc
    E(GM16.completeGraph n).ncard
      ≤ ((S.image fun p => s(p.1, p.2)) : Set (Sym2 (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S.image fun p => s(p.1, p.2)).card := Set.ncard_coe_finset _
    _ ≤ S.card := Finset.card_image_le
    _ = n * (n - 1) / 2 := card_lt_pairs n

/-! ## 3. Minor transfer: `GM16.IsIsoMinor K_{h₀}` → `(completeGraph h).HasMinor J` -/

private theorem hasMinor_completeGraph_of_isIsoMinor {J : Graph} {h h₀ : ℕ}
    (hle : h ≤ h₀) (hiso : IsIsoMinor (GM16.completeGraph h₀) (simpleToGMGraph J)) :
    (completeGraph h).HasMinor J := by
  classical
  obtain ⟨G', hG'_le, C, _, ⟨iso⟩⟩ := hiso
  let rel : ℕ → ℕ → Prop := fun a b => ∃ e ∈ C, G'.IsLink e a b
  have hrel_symm : ∀ {a b}, rel a b → rel b a := fun ⟨e, he, hl⟩ => ⟨e, he, hl.symm⟩
  have hrt_symm : ∀ {a b}, Relation.ReflTransGen rel a b → Relation.ReflTransGen rel b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (hrel_symm hstep) ih
  let f : ℕ → Set ℕ := fun v => {w | Relation.ReflTransGen rel v w}
  have hf_mem : ∀ v, v ∈ f v := fun _ => Relation.ReflTransGen.refl
  have hf_eq_of_mem : ∀ {u v}, v ∈ f u → f u = f v := by
    intro u v huv
    ext w
    exact ⟨fun huw => Relation.ReflTransGen.trans (hrt_symm huv) huw,
           fun hvw => Relation.ReflTransGen.trans huv hvw⟩
  let L := GM16.completeGraph h₀
  let comp : Fin h₀ → Set ℕ := fun x => (iso.vertexEquiv ⟨x, Set.mem_univ x⟩).1
  have hcomp_eq : ∀ x : Fin h₀, ∃ v₀ ∈ V(G'), comp x = f v₀ := by
    intro x
    have hv : comp x ∈ f '' V(G') := (iso.vertexEquiv ⟨x, Set.mem_univ x⟩).2
    obtain ⟨v₀, hv₀, heq⟩ := hv
    exact ⟨v₀, hv₀, heq.symm⟩
  have hcomp_sub : ∀ x : Fin h₀, ∀ w ∈ comp x, w < J.n := by
    intro x w hw
    obtain ⟨v₀, hv₀, hfx⟩ := hcomp_eq x
    rw [hfx] at hw
    have hmemG' : w ∈ V(G') := by
      induction hw with
      | refl => exact hv₀
      | tail _ hstep _ =>
        obtain ⟨_, _, hlink⟩ := hstep
        exact hlink.right_mem
    exact hG'_le.vertexSet_mono hmemG'
  have hcomp_fin : ∀ x : Fin h₀, (comp x).Finite := fun x =>
    (Finset.range J.n).finite_toSet.subset fun w hw => Finset.mem_range.mpr (hcomp_sub x w hw)
  have hcomp_conn : ∀ x : Fin h₀, J.IsConnectedSet (comp x) := by
    intro x
    obtain ⟨v₀, _, hfx⟩ := hcomp_eq x
    have hv₀_in : v₀ ∈ comp x := hfx ▸ hf_mem v₀
    have hreach : ∀ w (hw : w ∈ comp x),
        (J.adj.induce (comp x)).Reachable ⟨v₀, hv₀_in⟩ ⟨w, hw⟩ := by
      intro w hw
      have hrt : Relation.ReflTransGen rel v₀ w := by rw [hfx] at hw; exact hw
      induction hrt with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail a b hrt_a hstep ih =>
        have ha_in : a ∈ comp x := hfx ▸ hrt_a
        obtain ⟨e, _, hlink⟩ := hstep
        have hadj : J.adj.Adj a b := (hG'_le.isLink_mono hlink).2.2.1
        exact (ih ha_in).trans (SimpleGraph.Adj.reachable hadj)
    refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_) ⟨⟨v₀, hv₀_in⟩⟩
    exact (hreach a ha).symm.trans (hreach b hb)
  have hcomp_disj : ∀ x y : Fin h₀, x ≠ y → Disjoint (comp x) (comp y) := by
    intro x y hxy
    rw [Set.disjoint_left]
    intro w hwx hwy
    obtain ⟨vx, _, hfx⟩ := hcomp_eq x
    obtain ⟨vy, _, hfy⟩ := hcomp_eq y
    have h1 : f vx = f w := hf_eq_of_mem (hfx ▸ hwx)
    have h2 : f vy = f w := hf_eq_of_mem (hfy ▸ hwy)
    have hEq : comp x = comp y := by rw [hfx, hfy, h1, h2]
    have hsub : (⟨x, Set.mem_univ x⟩ : V(L)) = ⟨y, Set.mem_univ y⟩ :=
      iso.vertexEquiv.injective (Subtype.ext hEq)
    exact hxy (congrArg Subtype.val hsub)
  have hcomp_edge : ∀ x y : Fin h₀, x ≠ y →
      ∃ j : Fin J.m, ∃ a ∈ comp x, ∃ b ∈ comp y, Joins (J.edge j) a b := by
    intro x y hxy
    have heL : s(x, y) ∈ E(L) := ⟨x, y, hxy, rfl⟩
    have hlinkL : L.IsLink s(x, y) x y := ⟨hxy, rfl⟩
    have hlinkC : (contract G' C).IsLink (iso.edgeEquiv ⟨s(x, y), heL⟩).1 (comp x) (comp y) :=
      (iso.isLink_iff ⟨s(x, y), heL⟩ ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩).mp hlinkL
    have hlinkM : (G'.map f).IsLink (iso.edgeEquiv ⟨s(x, y), heL⟩).1 (comp x) (comp y) :=
      hlinkC.1
    rw [_root_.Graph.map_isLink] at hlinkM
    obtain ⟨a, b, hlinkG', hfa, hfb⟩ := hlinkM
    have ha : a ∈ comp x := hfa ▸ hf_mem a
    have hb : b ∈ comp y := hfb ▸ hf_mem b
    have hadjJ : J.adj.Adj a b := (hG'_le.isLink_mono hlinkG').2.2.1
    obtain ⟨_, e, he, hjoins⟩ := hadjJ
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem he
    exact ⟨⟨idx, hidx⟩, a, ha, b, hb, by change Joins J.edges[idx] a b; rw [hget]; exact hjoins⟩
  -- Build `MinorModel` for `completeGraph h` in `J`.
  let emb : Fin h → Fin h₀ := fun x => ⟨x.1, lt_of_lt_of_le x.2 hle⟩
  have hedge_lt : ∀ j : Fin (completeGraph h).m,
      ((completeGraph h).edge j).1 < ((completeGraph h).edge j).2 ∧
      ((completeGraph h).edge j).2 < h := fun j =>
    mem_completeGraph_edges_iff.mp (List.getElem_mem j.2)
  have hedge_ex : ∀ j : Fin (completeGraph h).m,
      ∃ (idx : Fin J.m) (a : ℕ) (b : ℕ),
        a ∈ comp (emb ⟨((completeGraph h).edge j).1, by have := hedge_lt j; omega⟩) ∧
        b ∈ comp (emb ⟨((completeGraph h).edge j).2, (hedge_lt j).2⟩) ∧
        Joins (J.edge idx) a b := by
    intro j
    have hlt := hedge_lt j
    have hne : emb ⟨((completeGraph h).edge j).1, by omega⟩ ≠
        emb ⟨((completeGraph h).edge j).2, hlt.2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp [emb] at this; omega
    obtain ⟨idx, a, ha, b, hb, hjoins⟩ := hcomp_edge _ _ hne
    exact ⟨idx, a, b, ha, hb, hjoins⟩
  choose eIdx ea eb hea heb hejoins using hedge_ex
  let M : MinorModel :=
    { branch := List.ofFn fun x : Fin h => (hcomp_fin (emb x)).toFinset.toList
      edge := List.ofFn fun j : Fin (completeGraph h).m => (eIdx j).1 }
  have hbranch_eq : ∀ (x : ℕ) (hx : x < h), M.branchSet x = comp (emb ⟨x, hx⟩) := by
    intro x hx
    ext v
    have hlt : x < M.branch.length := by simp [M, hx]
    simp only [MinorModel.branchSet, mem_ofPred_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, M, List.getElem_ofFn,
      Finset.mem_toList, Set.Finite.mem_toFinset]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [M, completeGraph]
  · simp [M]
  · intro x hx v hv
    rw [hbranch_eq x hx] at hv
    exact hcomp_sub (emb ⟨x, hx⟩) v hv
  · intro x hx
    rw [hbranch_eq x hx]
    exact hcomp_conn (emb ⟨x, hx⟩)
  · intro x hx y hy hxy
    rw [hbranch_eq x hx, hbranch_eq y hy]
    exact hcomp_disj _ _ (fun h => hxy (congrArg Fin.val h))
  · intro j
    have hjlt : j.1 < M.edge.length := by simp [M]
    have hget : M.edge.getD j.1 0 = (eIdx j).1 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some,
        M, List.getElem_ofFn]
    have hlt := hedge_lt j
    refine ⟨by rw [hget]; exact (eIdx j).2, ea j, ?_, eb j, ?_, ?_⟩
    · rw [hbranch_eq _ (by omega)]; exact hea j
    · rw [hbranch_eq _ hlt.2]; exact heb j
    · have hfin : (⟨M.edge.getD j.1 0, by rw [hget]; exact (eIdx j).2⟩ : Fin J.m) = eIdx j :=
        Fin.ext hget
      rw [hfin]; exact hejoins j

/-! ## 4. Trivial apex-free almost embedding on an empty vertex set -/

private def emptyBaseMap : BaseMap where
  toMap := Map.sphere
  lab _ := none
  real _ := false

private theorem emptyBaseMap_isValid : emptyBaseMap.IsValid :=
  ⟨⟨Map.sphere_isClosed, fun _ => ⟨rfl, rfl⟩, fun _ _ _ h => by cases h⟩,
   fun _ => ⟨rfl, rfl⟩,
   fun _ h => absurd h Bool.false_ne_true,
   fun _ _ h => absurd h Bool.false_ne_true⟩

private theorem exists_trivial_almostEmbedding_of_small_bag {J : Graph} {D : TreeDecomp}
    (t : Fin D.k) {a g v w : ℕ} (hcard : (D.bag t).card ≤ a) :
    ∃ (A : Finset ℕ) (E : AlmostEmbedding),
      A ⊆ D.bag t ∧ A.card ≤ a ∧
      E.apex = [] ∧
      E.IsAlmostEmbedding (deleteSimpleVerts (D.torso J t) A) (D.bag t \ A) ∧
      2 - E.map.eulerChar ≤ (g : ℤ) ∧
      E.vortices.length ≤ v ∧
      ∀ W ∈ E.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ w := by
  let E : AlmostEmbedding := { apex := [], map := emptyBaseMap, vortices := [] }
  refine ⟨D.bag t, E, Finset.Subset.refl _, hcard, rfl, ?_, ?_, by simp [E], fun _ h => by simp [E] at h⟩
  · refine ⟨emptyBaseMap_isValid, fun _ h => by simp [E] at h, ?_, ?_, fun _ h => by simp [E] at h,
      ?_, ?_, fun i => Fin.elim0 i, fun _ h => by simp [E] at h, fun _ h => by simp [E] at h,
      fun _ h => by simp [E] at h, fun i => Fin.elim0 i⟩
    · rintro _ ⟨_, h⟩; cases h
    · rintro _ _ ⟨_, h, _⟩; exact absurd h Bool.false_ne_true
    · intro v hv; simp at hv
    · rintro u v ⟨⟨_, hu, _, _⟩, hnu, _⟩ _ _; exact absurd hu hnu
  · change 2 - Map.sphere.eulerChar ≤ (g : ℤ)
    rw [Map.eulerChar_sphere]; omega

/-! ## 5. Per-torso almost embedding extraction -/

private theorem exists_torso_almostEmbedding {J : Graph}
    {adh apex genus vort width bagOrd : ℕ}
    (hadh_apex : adh ≤ apex) (hwidth_le : width ≤ bagOrd)
    {ι : Type} [Fintype ι] {T : SimpleGraph ι} {τ : ι → _root_.Graph ℕ (Sym2 ℕ ⊕ ℕ)}
    (htd : IsGraphTreeDecomposition (liftEdgeInl (simpleToGMGraph J)) T τ)
    {D : TreeDecomp} (eTree : Fin D.k ≃ ι)
    (hD_bag_iff : ∀ (i : Fin D.k) (v : ℕ), v ∈ D.bag i ↔ v ∈ V(τ (eTree i)))
    (hD_tree_adj : ∀ i j : Fin D.k, D.tree.Adj i j ↔ T.Adj (eTree i) (eTree j))
    (t : Fin D.k)
    (htorso_dich : ∀ (H' : _root_.Graph ℕ (Sym2 ℕ ⊕ ℕ)), E(H').Finite →
      IsTorsoOfDesign (graphVertexDesign T τ (eTree t)) H' →
      V(H').ncard ≤ adh ∨
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (a b : ℕ)
        (_ : Nonempty (S ≃ₜ SurfaceModel a b 0)) (H₀ : _root_.Graph ℕ (Sym2 ℕ ⊕ ℕ)),
        2 * a + b ≤ genus ∧ IsVertexExtension apex H' H₀ ∧
        IsOutgrowthByRings S H₀ vort width) :
    ∃ (A : Finset ℕ) (E : AlmostEmbedding),
      A ⊆ D.bag t ∧ A.card ≤ apex ∧
      E.apex = [] ∧
      E.IsAlmostEmbedding (deleteSimpleVerts (D.torso J t) A) (D.bag t \ A) ∧
      2 - E.map.eulerChar ≤ (genus : ℤ) ∧
      E.vortices.length ≤ vort ∧
      ∀ W ∈ E.vortices, ∀ b ∈ W.bags, b.toFinset.card ≤ bagOrd := by
  classical
  let G := simpleToGMGraph J
  have hVG_lift : V(liftEdgeInl G).Finite := simpleToGMGraph_finite_V J
  have hEG_lift : E(liftEdgeInl G).Finite := (simpleToGMGraph_finite_E J).image Sum.inl
  obtain ⟨H', hEH', hTorso, hclique⟩ :=
    GM16.exists_cliqueFilledTorso_of_treeDecomposition hVG_lift hEG_lift htd (eTree t)
  have hVH' : V(H').Finite := by
    rw [← hTorso.1]
    exact hVG_lift.subset (htd.le_G (eTree t)).vertexSet_mono
  have hSimpleShadow_H' : ∀ u v : ℕ, (simpleShadow H').Adj u v ↔ (D.torso J t).Adj u v := by
    intro u v
    constructor
    · rintro ⟨hne, e, hlink⟩
      have hu : u ∈ D.bag t := (hD_bag_iff t u).mpr (hTorso.1 ▸ hlink.left_mem)
      have hv : v ∈ D.bag t := (hD_bag_iff t v).mpr (hTorso.1 ▸ hlink.right_mem)
      refine ⟨hne, hu, hv, ?_⟩
      by_cases he : e ∈ E(τ (eTree t))
      · have hlink_τ : (τ (eTree t)).IsLink e u v := (hTorso.2.1.isLink_iff he).mpr hlink
        obtain ⟨_, _, _, _, hadjJ, _⟩ := (htd.le_G (eTree t)).isLink_mono hlink_τ
        exact Or.inl hadjJ
      · obtain ⟨X, ⟨s, hadj_ts, rfl⟩, hX⟩ := hTorso.2.2 e ⟨hlink.edge_mem, he⟩
        have hus : u ∈ V(τ s) := (hX u hlink.inc_left).2
        have hvs : v ∈ V(τ s) := (hX v hlink.inc_right).2
        refine Or.inr ⟨eTree.symm s, (hD_tree_adj t (eTree.symm s)).mpr (by simpa using hadj_ts),
          (hD_bag_iff _ u).mpr (by simpa using hus), (hD_bag_iff _ v).mpr (by simpa using hvs)⟩
    · rintro ⟨hne, hu, hv, hadjJ | ⟨s, hts, hus, hvs⟩⟩
      · refine ⟨hne, ?_⟩
        have hu_lt : u < J.n := (htd.le_G (eTree t)).vertexSet_mono ((hD_bag_iff t u).mp hu)
        have hv_lt : v < J.n := (htd.le_G (eTree t)).vertexSet_mono ((hD_bag_iff t v).mp hv)
        have heG : (Sum.inl s(u, v) : Sym2 ℕ ⊕ ℕ) ∈ E(liftEdgeInl G) :=
          ⟨s(u, v), ⟨u, v, hu_lt, hv_lt, hadjJ, rfl⟩, rfl⟩
        rw [← htd.edgeSet_union] at heG
        obtain ⟨s₀, hs₀⟩ := Set.mem_iUnion.mp heG
        have hlink₀ : (τ s₀).IsLink (Sum.inl s(u, v)) u v :=
          ((htd.le_G s₀).isLink_iff hs₀).mpr ⟨s(u, v), rfl, hu_lt, hv_lt, hadjJ, rfl⟩
        by_cases hEq : s₀ = eTree t
        · subst hEq
          exact ⟨Sum.inl s(u, v), hTorso.2.1.isLink_mono hlink₀⟩
        · obtain ⟨w⟩ := htd.isTree.1 (eTree t) s₀
          let p := w.toPath
          cases hp : p.1 with
          | nil => exact absurd rfl hEq
          | @cons _ s₁ _ hadj_ts₁ p' =>
            have hs₁_sup : s₁ ∈ p.1.support := by rw [hp]; simp
            have hsub_s₁ : V(τ (eTree t)) ∩ V(τ s₀) ⊆ V(τ s₁) :=
              htd.inter_subset_of_mem_path p.1 p.2 hs₁_sup
            have hu_in : u ∈ V(τ (eTree t)) ∩ V(τ s₁) :=
              ⟨(hD_bag_iff t u).mp hu, hsub_s₁ ⟨(hD_bag_iff t u).mp hu, hlink₀.left_mem⟩⟩
            have hv_in : v ∈ V(τ (eTree t)) ∩ V(τ s₁) :=
              ⟨(hD_bag_iff t v).mp hv, hsub_s₁ ⟨(hD_bag_iff t v).mp hv, hlink₀.right_mem⟩⟩
            exact hclique s₁ hadj_ts₁ u hu_in v hv_in hne
      · refine ⟨hne, ?_⟩
        exact hclique (eTree s) ((hD_tree_adj t s).mp hts)
          u ⟨(hD_bag_iff t u).mp hu, (hD_bag_iff s u).mp hus⟩
          v ⟨(hD_bag_iff t v).mp hv, (hD_bag_iff s v).mp hvs⟩ hne
  rcases htorso_dich H' hEH' hTorso with hsmall | ⟨S, topS, t2S, a, b, ⟨e⟩, H₀, hgenus, ⟨Z, hZ_sub, hZ_card, hdel_eq⟩, hout⟩
  · have hbag_card : (D.bag t).card ≤ apex := by
      have hEq : ((D.bag t : Finset ℕ) : Set ℕ) = V(H') := by
        ext v; rw [← hTorso.1]; exact hD_bag_iff t v
      have hle_adh : (D.bag t).card ≤ adh := by
        rw [← Set.ncard_coe_finset, hEq]; exact hsmall
      exact hle_adh.trans hadh_apex
    exact exists_trivial_almostEmbedding_of_small_bag t hbag_card
  · let _ : TopologicalSpace S := topS
    let _ : T2Space S := t2S
    have : T2Space (SurfaceModel a b 0) := (presents_ew a b 0).1
    have hout_model : IsOutgrowthByRings (SurfaceModel a b 0) (GM09.deleteVertices H' Z) vort width := by
      rw [hdel_eq]
      exact isOutgrowthByRings_of_homeomorph e hout
    let H_del := GM09.deleteVertices H' Z
    have hV_del : V(H_del).Finite := hVH'.subset sdiff_subset
    have hE_del : E(H_del).Finite := hEH'.subset (_root_.Graph.induce_le sdiff_subset).edgeSet_mono
    obtain ⟨E, hapex, hAE, heul, hvort, hbag⟩ :=
      exists_almostEmbedding_of_isOutgrowthByRings hV_del hE_del hout_model
    let A : Finset ℕ := (hVH'.subset hZ_sub).toFinset
    have hA_sub : A ⊆ D.bag t := fun v hv =>
      (hD_bag_iff t v).mpr (hTorso.1 ▸ hZ_sub ((hVH'.subset hZ_sub).mem_toFinset.mp hv))
    have hA_card : A.card ≤ apex := by
      rw [← Set.ncard_eq_toFinset_card Z (hVH'.subset hZ_sub)]
      exact hZ_card
    have hV_eq : hV_del.toFinset = D.bag t \ A := by
      ext v
      simp only [Set.Finite.mem_toFinset, H_del, GM09.deleteVertices, Finset.mem_sdiff, A,
        hD_bag_iff, ← hTorso.1]
      rfl
    have hG_eq : simpleShadow H_del = deleteSimpleVerts (D.torso J t) A := by
      ext u v
      simp only [deleteSimpleVerts]
      rw [← hSimpleShadow_H' u v]
      simp only [simpleShadow, H_del, GM09.deleteVertices,
        _root_.Graph.induce_isLink, Set.mem_sdiff, A, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨hne, e, hlink, ⟨_, huZ⟩, ⟨_, hvZ⟩⟩
        exact ⟨⟨hne, e, hlink⟩, huZ, hvZ⟩
      · rintro ⟨⟨hne, e, hlink⟩, huZ, hvZ⟩
        exact ⟨hne, e, hlink, ⟨hlink.left_mem, huZ⟩, ⟨hlink.right_mem, hvZ⟩⟩
    rw [hV_eq, hG_eq] at hAE
    refine ⟨A, E, hA_sub, hA_card, hapex, hAE, ?_, hvort, ?_⟩
    · have hgen : (2 * a + b : ℤ) ≤ (genus : ℤ) := by
        exact_mod_cast hgenus
      exact heul.trans hgen
    · intro W hW bag hbag_mem
      exact (hbag W hW bag hbag_mem).trans hwidth_le

/-! ## 6. Main theorem: `KTWTheorem163Statement` from `GraphMinor` -/

/-- **Global structure theorem for `K_h`-minor-free graphs (`[KTW, Theorem 16.3]`):**
The computable bounds
`gm16Adh, gm16Apex, gm16Genus, gm16Vortices, gm16BagOrder` satisfy `KTWTheorem163Statement`,
producing a literal `MinorDecomp.TreeDecomp` and literal `MinorDecomp.AlmostEmbedding`s (Bridge B1). -/
public theorem ktw_theorem_16_3 :
    KTWTheorem163Statement gm16Adh gm16Apex gm16Genus gm16Vortices gm16BagOrder := by
  classical
  refine ⟨computable_gm16Adh, computable_gm16Apex, computable_gm16Genus,
    computable_gm16Vortices, computable_gm16BagOrder, one_le_gm16BagOrder, ?_⟩
  intro h J hJ_simple hNoMinor
  -- Handle the empty graph `J.n = 0` separately (`IsTreeDecomposition` requires `D.k = 1`).
  by_cases hJn0 : J.n = 0
  · let D : TreeDecomp := { bags := [[]], treeEdges := [] }
    have hD_k : D.k = 1 := rfl
    have hD_bag0 : ∀ t : Fin D.k, D.bag t = ∅ := fun t => by
      have ht : t.1 = 0 := by omega
      simp [D, TreeDecomp.bag, ht]
    refine ⟨D, ?_, ?_, ?_⟩
    · refine ⟨fun _ h => by simp [D] at h, by simp [D], ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨@SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨0, by decide⟩⟩, fun _ c hc => ?_⟩
        · have : a = b := Fin.ext (by omega)
          rw [this]
        · cases c with
          | nil => exact hc.ne_nil rfl
          | cons hadj _ => rcases hadj with ⟨_, _, he, _⟩; simp [D] at he
      · intro t v hv; rw [hD_bag0 t] at hv; simp at hv
      · intro v hv; omega
      · intro e he; have := hJ_simple.1 e he; omega
      · intro v hv; omega
    · intro s t hst; rcases hst with ⟨_, _, he, _⟩; simp [D] at he
    · intro t
      refine exists_trivial_almostEmbedding_of_small_bag t ?_
      rw [hD_bag0 t]; simp
  -- Non-empty graph case `0 < J.n`.
  have hJn_pos : 0 < J.n := Nat.pos_of_ne_zero hJn0
  let G := simpleToGMGraph J
  have hVG : V(G).Finite := simpleToGMGraph_finite_V J
  have hEG : E(G).Finite := simpleToGMGraph_finite_E J
  have hNoIsoMinor : ¬ IsIsoMinor (GM16.completeGraph (max 5 h)) G := fun hiso =>
    hNoMinor (hasMinor_completeGraph_of_isIsoMinor (le_max_right 5 h) hiso)
  obtain ⟨ι, hfin, T, τ, htd, hadh, htorso_dich⟩ :=
    GM16.theorem_1_3_treeDecomp_explicit.{0, 0, 0, 0, 0}
      (GM16.completeGraph (max 5 h)) (Set.toFinite _) (Set.toFinite _)
      (gm16CompleteGraph_ncard_V (max 5 h)) (gm16CompleteGraph_ncard_E (max 5 h))
      G hVG hEG hNoIsoMinor
  -- Build `D : MinorDecomp.TreeDecomp` from `(ι, T, τ)`.
  have hι_ne : Nonempty ι := by
    have h0 : (0 : ℕ) ∈ V(liftEdgeInl G) := hJn_pos
    rw [← htd.vertexSet_union] at h0
    obtain ⟨t, _⟩ := Set.mem_iUnion.mp h0
    exact ⟨t⟩
  let k := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  let eqv : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let pairsT : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p => p.1.1 < p.2.1 ∧ T.Adj (eqv p.1) (eqv p.2)
  let D : TreeDecomp :=
    { bags := List.ofFn fun i : Fin k => (hVG.subset (htd.le_G (eqv i)).vertexSet_mono).toFinset.toList
      treeEdges := pairsT.toList.map fun p => (p.1.1, p.2.1) }
  have hD_k : D.k = k := List.length_ofFn
  let eTree : Fin D.k ≃ ι := (Fin.castOrderIso hD_k).toEquiv.trans eqv
  have heTree_eq : ∀ i : Fin D.k, eTree i = eqv ⟨i.1, hD_k ▸ i.2⟩ := fun _ => rfl
  have hD_bag_iff : ∀ (i : Fin D.k) (v : ℕ), v ∈ D.bag i ↔ v ∈ V(τ (eTree i)) := by
    intro i v
    have hilt : i.1 < D.bags.length := i.2
    simp only [TreeDecomp.bag, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt,
      Option.getD_some, D, List.getElem_ofFn, List.mem_toFinset, Finset.mem_toList,
      Set.Finite.mem_toFinset, heTree_eq]
  have hD_tree_adj : ∀ i j : Fin D.k, D.tree.Adj i j ↔ T.Adj (eTree i) (eTree j) := by
    intro i j
    simp only [TreeDecomp.tree, D, List.mem_map, Finset.mem_toList, pairsT, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and, Joins]
    constructor
    · rintro ⟨_, _, ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · have hia : eqv a = eTree i := by rw [heTree_eq]; congr 1; exact Fin.ext ha
        have hjb : eqv b = eTree j := by rw [heTree_eq]; congr 1; exact Fin.ext hb
        rwa [← hia, ← hjb]
      · have hib : eqv b = eTree i := by rw [heTree_eq]; congr 1; exact Fin.ext hb
        have hja : eqv a = eTree j := by rw [heTree_eq]; congr 1; exact Fin.ext ha
        rw [← hib, ← hja]; exact hab.symm
    · intro hadj
      have hne : i ≠ j := fun h => T.loopless.irrefl _ (h ▸ hadj)
      refine ⟨hne, ?_⟩
      let i' : Fin k := ⟨i.1, hD_k ▸ i.2⟩
      let j' : Fin k := ⟨j.1, hD_k ▸ j.2⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact ⟨(i'.1, j'.1), ⟨(i', j'), ⟨hlt, hadj⟩, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨(j'.1, i'.1), ⟨(j', i'), ⟨hgt, hadj.symm⟩, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  let treeIso : D.tree ≃g T := { eTree with map_rel_iff' := fun {a b} => (hD_tree_adj a b).symm }
  -- Verify `D.IsTreeDecomposition J` and `D.AdhesionAtMost (gm16Adh h)`.
  have hD_isTD : D.IsTreeDecomposition J := by
    refine ⟨?_, ?_, ?_, fun h0 => absurd h0 hJn0, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [D, List.mem_map, Finset.mem_toList, pairsT, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and] at he
      obtain ⟨⟨a, b⟩, ⟨hlt, _⟩, rfl⟩ := he
      exact ⟨hD_k.symm ▸ a.2, hD_k.symm ▸ b.2, by omega⟩
    · have hmap : (D.treeEdges.map fun e => s(e.1, e.2)) =
          pairsT.toList.map fun p => s(p.1.1, p.2.1) := by
        simp [D, List.map_map, Function.comp_def]
      rw [hmap]
      refine (Finset.nodup_toList pairsT).map_on ?_
      intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.1
      have hq' := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · omega
    · exact ⟨treeIso.connected_iff.mpr htd.isTree.1,
        fun _ c hc => htd.isTree.2 (c.map treeIso.toHom) (hc.map treeIso.injective)⟩
    · intro t v hv
      exact htd.le_G (eTree t) |>.vertexSet_mono ((hD_bag_iff t v).mp hv)
    · intro v hv
      have hvG : v ∈ V(liftEdgeInl G) := hv
      rw [← htd.vertexSet_union] at hvG
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hvG
      exact ⟨eTree.symm u, (hD_bag_iff _ v).mpr (by simpa using hu)⟩
    · intro e he
      have ⟨h1, h2⟩ := hJ_simple.1 e he
      have hne := hJ_simple.2.1 e he
      have hadj : J.adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
      have heG : (Sum.inl s(e.1, e.2) : Sym2 ℕ ⊕ ℕ) ∈ E(liftEdgeInl G) :=
        ⟨s(e.1, e.2), ⟨e.1, e.2, h1, h2, hadj, rfl⟩, rfl⟩
      rw [← htd.edgeSet_union] at heG
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp heG
      have hlink : (τ u).IsLink (Sum.inl s(e.1, e.2)) e.1 e.2 :=
        ((htd.le_G u).isLink_iff hu).mpr ⟨s(e.1, e.2), rfl, h1, h2, hadj, rfl⟩
      refine ⟨eTree.symm u, (hD_bag_iff _ e.1).mpr (by simpa using hlink.left_mem),
        (hD_bag_iff _ e.2).mpr (by simpa using hlink.right_mem)⟩
    · intro v hv
      have hvG : v ∈ V(liftEdgeInl G) := hv
      rw [← htd.vertexSet_union] at hvG
      obtain ⟨u₀, hu₀⟩ := Set.mem_iUnion.mp hvG
      have hu₀_in : eTree.symm u₀ ∈ {t : Fin D.k | v ∈ D.bag t} :=
        (hD_bag_iff _ v).mpr (by simpa using hu₀)
      refine @SimpleGraph.Connected.mk _ _ (fun ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => ?_) ⟨⟨eTree.symm u₀, hu₀_in⟩⟩
      have hv1 : v ∈ V(τ (eTree t₁)) := (hD_bag_iff t₁ v).mp ht₁
      have hv2 : v ∈ V(τ (eTree t₂)) := (hD_bag_iff t₂ v).mp ht₂
      obtain ⟨w⟩ := htd.isTree.1 (eTree t₁) (eTree t₂)
      let p := w.toPath
      have hwalk : ∀ {x y : ι} (q : T.Walk x y),
          (∀ z ∈ q.support, v ∈ V(τ z)) →
          ∀ (hx : eTree.symm x ∈ {t : Fin D.k | v ∈ D.bag t})
            (hy : eTree.symm y ∈ {t : Fin D.k | v ∈ D.bag t}),
            (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Reachable ⟨eTree.symm x, hx⟩ ⟨eTree.symm y, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons a b c hab q' ih =>
          intro hsup ha hc
          have hb : eTree.symm b ∈ {t : Fin D.k | v ∈ D.bag t} :=
            (hD_bag_iff _ v).mpr (by simpa using hsup b (by simp))
          have hadj_ind : (D.tree.induce {t : Fin D.k | v ∈ D.bag t}).Adj ⟨eTree.symm a, ha⟩ ⟨eTree.symm b, hb⟩ :=
            (hD_tree_adj _ _).mpr (by simpa using hab)
          exact (SimpleGraph.Adj.reachable hadj_ind).trans
            (ih (fun z hz => hsup z (by simp [hz])) hb hc)
      have hsup : ∀ z ∈ p.1.support, v ∈ V(τ z) := fun z hz =>
        htd.inter_subset_of_mem_path p.1 p.2 hz ⟨hv1, hv2⟩
      have hres := hwalk p.1 hsup (by simpa using ht₁) (by simpa using ht₂)
      simpa using hres
  have hD_adh : D.AdhesionAtMost (gm16Adh h) := by
    intro s t hst
    have hTadj : T.Adj (eTree s) (eTree t) := (hD_tree_adj s t).mp hst
    have hEq : ((D.bag s ∩ D.bag t : Finset ℕ) : Set ℕ) = V(τ (eTree s)) ∩ V(τ (eTree t)) := by
      ext v; simp [hD_bag_iff]
    rw [← Set.ncard_coe_finset, hEq]
    exact hadh (eTree s) (eTree t) hTadj
  refine ⟨D, hD_isTD, hD_adh, fun t =>
    exists_torso_almostEmbedding (gm16Adh_le_gm16Apex h) (le_max_right 1 _)
      htd eTree hD_bag_iff hD_tree_adj t (fun H' hEH' hTorso => ?_)⟩
  rcases htorso_dich (eTree t) H' hEH' hTorso with
    hsmall | ⟨S, topS, t2S, a, b, he, H₀, _, _, hgenus, _, hvext, hout⟩
  · exact Or.inl hsmall
  · exact Or.inr ⟨S, topS, t2S, a, b, he, H₀, hgenus, hvext, hout⟩

end MinorDecomp
