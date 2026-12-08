module

public import MinorDecomp.Dyn.Closure
public import MinorDecomp.Bridge.Menger
import MinorDecomp.Wram.FastArithHook

/-!
# Pulling Lemma (`[KL22, Lemma 4.8]` / `[Dyn2023, Lemma 4.8]`)

This file proves the **Pulling Lemma** from Korhonen and Lokshtanov,
*An Improved Parameterized Algorithm for Treewidth*, `arXiv:2211.07154v2` (August 2023),
Section 4.3 (Lemma 4.8 `lem:pull`), cited as Lemma 4.8
(`lem:pulling-lemma`) in `[Dyn2023]` (`arXiv:2304.01744v1`, Section 4.2).

## Proof structure
1. `menger_simpleGraph_in`: bridges `(G : SimpleGraph ℕ, VG : Finset ℕ)` to
   `MinorDecomp.Graph.exists_disjointPathsIn_of_separatorIn` (`MinorDecomp/Bridge/Menger.lean`).
2. `IsTripleSeparation G VG A S B`: pairwise-disjoint partition `(A, S, B)` of `VG` with no edges
   between `A` and `B`.
3. `IsLinked G VG S T`: every `(S, T)`-separator in `G[VG]` has size at least `|S|`.
4. `exists_disjoint_paths_in_sep`: when `(A, S, B)` is a separation and `S` is linked into
   `R ⊆ S ∪ B` in `G[VG]`, Menger's theorem in `G[S ∪ B]` produces `|S|` pairwise vertex-disjoint
   paths from `S` to `R` lying entirely in `S ∪ B`.
5. **Lemma 4.8** (`lemma_4_8`, Pulling Lemma): given a `RootedTD` `D` of `torso G VG X`, a
   separation `(A, S, B)` of `(G, VG)`, and a node `r` such that `S` is linked into
   `D.bag r ∩ (S ∪ B)`, constructs `D'` with `D'.tree = D.tree`, `|D'.bag t| ≤ |D.bag t|` for all
   `t`, `S ⊆ D'.bag r`, and `D'.IsRootedTD (torso G VG ((X ∩ A) ∪ S)) ((X ∩ A) ∪ S)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-! ## Separations, linkedness, and Menger bridge for `(SimpleGraph ℕ, Finset ℕ)` -/

/-- A triple separation `(A, S, B)` of `(G, VG)` (`[KL22, §2]`, `[Dyn2023, §4.2]`): `A`, `S`, `B`
are pairwise disjoint, `A ∪ S ∪ B = VG`, and `G` has no edge between `A` and `B`. -/
def IsTripleSeparation (G : SimpleGraph ℕ) (VG A S B : Finset ℕ) : Prop :=
  A ∪ S ∪ B = VG ∧
  Disjoint A S ∧ Disjoint S B ∧ Disjoint A B ∧
  ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v

/-- `K` is an `(X₁, X₂)`-separator inside `G[V]` (`K ⊆ V` intersects every walk in `G[V]` from
`X₁` to `X₂`). -/
def IsSimpleSeparatorIn (G : SimpleGraph ℕ) (V X₁ X₂ K : Finset ℕ) : Prop :=
  K ⊆ V ∧ ∀ u ∈ X₁, ∀ v ∈ X₂, ∀ p : G.Walk u v,
    (∀ w ∈ p.support, w ∈ V) → ∃ w ∈ p.support, w ∈ K

/-- `S` is linked into `T` in `(G, VG)` (`[KL22, §2]`, `[Dyn2023, §4.2]`): every `(S, T)`-separator
in `G[VG]` has size at least `|S|`. -/
def IsLinked (G : SimpleGraph ℕ) (VG S T : Finset ℕ) : Prop :=
  ∀ K : Finset ℕ, IsSimpleSeparatorIn G VG S T K → S.card ≤ K.card

/-- A simple path in `G[V]` from `X₁` to `X₂`. -/
structure SimpleXYPath (G : SimpleGraph ℕ) (V X₁ X₂ : Finset ℕ) where
  start : ℕ
  finish : ℕ
  start_mem : start ∈ X₁
  finish_mem : finish ∈ X₂
  walk : G.Walk start finish
  isPath : walk.IsPath
  inV : ∀ w ∈ walk.support, w ∈ V

/-- Convert `(G : SimpleGraph ℕ, V : Finset ℕ)` into a statement `Graph` agreeing with `G` on `V`. -/
private noncomputable def toStatementGraph (G : SimpleGraph ℕ) (V : Finset ℕ) : Graph :=
  letI := Classical.decRel G.Adj
  { n := V.sup id + 1
    edges := ((V ×ˢ V).filter fun p => G.Adj p.1 p.2).toList }

private lemma toStatementGraph_adj_iff {G : SimpleGraph ℕ} {V : Finset ℕ}
    {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    (toStatementGraph G V).adj.Adj u v ↔ G.Adj u v := by
  classical
  simp only [Graph.adj, toStatementGraph, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro ⟨_, _, hmem, hpair⟩
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem.2
    · exact hmem.2.symm
  · intro hadj
    exact ⟨G.ne_of_adj hadj, (u, v), ⟨⟨hu, hv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma walk_to_stmt {G : SimpleGraph ℕ} {V : Finset ℕ} {u v : ℕ}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ V) :
    ∃ q : (toStatementGraph G V).adj.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    have ha : a ∈ V := hp a (SimpleGraph.Walk.start_mem_support _)
    have hb : b ∈ V := hp b (List.mem_cons_of_mem a rest.start_mem_support)
    have hrest : ∀ w ∈ rest.support, w ∈ V := fun w hw => hp w (List.mem_cons_of_mem a hw)
    obtain ⟨q, hq⟩ := ih hrest
    exact ⟨.cons ((toStatementGraph_adj_iff ha hb).mpr hab) q, by simp [hq]⟩

private lemma walk_from_stmt {G : SimpleGraph ℕ} {V : Finset ℕ} {u v : ℕ}
    (p : (toStatementGraph G V).adj.Walk u v) (hp : ∀ w ∈ p.support, w ∈ V) :
    ∃ q : G.Walk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    have ha : a ∈ V := hp a (SimpleGraph.Walk.start_mem_support _)
    have hb : b ∈ V := hp b (List.mem_cons_of_mem a rest.start_mem_support)
    have hrest : ∀ w ∈ rest.support, w ∈ V := fun w hw => hp w (List.mem_cons_of_mem a hw)
    obtain ⟨q, hq⟩ := ih hrest
    exact ⟨.cons ((toStatementGraph_adj_iff ha hb).mp hab) q, by simp [hq]⟩

/-- **Menger's theorem in `G[V]`** for `SimpleGraph ℕ`, proved directly from
`MinorDecomp.Graph.exists_disjointPathsIn_of_separatorIn` (`MinorDecomp/Bridge/Menger.lean`). -/
theorem menger_simpleGraph_in {G : SimpleGraph ℕ} {V X₁ X₂ : Finset ℕ} {k : ℕ}
    (h : ∀ K : Finset ℕ, IsSimpleSeparatorIn G V X₁ X₂ K → k ≤ K.card) :
    ∃ P : Fin k → SimpleXYPath G V X₁ X₂,
      ∀ i j : Fin k, i ≠ j → ∀ w, w ∈ (P i).walk.support → w ∉ (P j).walk.support := by
  let Gs := toStatementGraph G V
  have hsep : ∀ K : Finset ℕ, Gs.IsSeparatorIn V X₁ X₂ K → k ≤ K.card := by
    intro K hK
    refine h K ⟨hK.1, fun u hu v hv p hpV => ?_⟩
    obtain ⟨q, hq⟩ := walk_to_stmt p hpV
    have hqV : ∀ w ∈ q.support, w ∈ V := fun w hw => hpV w (hq ▸ hw)
    obtain ⟨w, hw, hwK⟩ := (Graph.isSeparatorIn_iff_walk.mp hK).2 u hu v hv q hqV
    exact ⟨w, hq ▸ hw, hwK⟩
  obtain ⟨Q, hQV, hQdisj⟩ := Graph.exists_disjointPathsIn_of_separatorIn hsep
  have hlift : ∀ i : Fin k, ∃ q : G.Walk (Q i).start (Q i).finish, q.support = (Q i).walk.support :=
    fun i => walk_from_stmt (Q i).walk (hQV i)
  choose q hq using hlift
  refine ⟨fun i =>
    { start := (Q i).start
      finish := (Q i).finish
      start_mem := (Q i).start_mem
      finish_mem := (Q i).finish_mem
      walk := q i
      isPath := by
        rw [SimpleGraph.Walk.isPath_def, hq i]
        exact (Q i).isPath.support_nodup
      inV := fun w hw => hQV i w (hq i ▸ hw) }, ?_⟩
  intro i j hij w hwi hwj
  exact hQdisj i j hij w (hq i ▸ hwi) (hq j ▸ hwj)

/-! ## Helper lemmas on walks, separations, and torso connectedness -/

/-- Any walk in `G[VG]` from `u ∈ A` to `v ∈ B` in a separation `(A, S, B)` meets `S`. -/
lemma walk_meets_sep_of_tripleSep {G : SimpleGraph ℕ} {VG A S B : Finset ℕ}
    (hsep : IsTripleSeparation G VG A S B) {u v : ℕ}
    (p : G.Walk u v) (hpVG : ∀ w ∈ p.support, w ∈ VG)
    (hu : u ∈ A) (hv : v ∈ B) :
    ∃ w ∈ p.support, w ∈ S := by
  induction p with
  | nil => exact absurd hv (Finset.disjoint_left.mp hsep.2.2.2.1 hu)
  | @cons a b c hab rest ih =>
    have hbVG : b ∈ VG := hpVG b (List.mem_cons_of_mem a rest.start_mem_support)
    rw [← hsep.1] at hbVG
    rcases Finset.mem_union.mp hbVG with hbAS | hbB
    · rcases Finset.mem_union.mp hbAS with hbA | hbS
      · obtain ⟨w, hw, hwS⟩ := ih (fun w hw => hpVG w (List.mem_cons_of_mem a hw)) hbA hv
        exact ⟨w, List.mem_cons_of_mem a hw, hwS⟩
      · exact ⟨b, List.mem_cons_of_mem a rest.start_mem_support, hbS⟩
    · exact absurd hab (hsep.2.2.2.2 a hu b hbB)

/-- Clean version by strong induction on `p.length`: every walk `p` in `G[VG]` from `S` to
`S ∪ B` has a suffix `q` from some `s ∈ S` to `v` lying entirely in `S ∪ B`. -/
lemma exists_suffix_in_union_of_tripleSep {G : SimpleGraph ℕ} {VG A S B : Finset ℕ}
    (hsep : IsTripleSeparation G VG A S B) {u v : ℕ}
    (p : G.Walk u v) (hpVG : ∀ w ∈ p.support, w ∈ VG)
    (hu : u ∈ S) (hv : v ∈ S ∪ B) :
    ∃ (s : ℕ), s ∈ S ∧ ∃ (q : G.Walk s v),
      (∀ w ∈ q.support, w ∈ p.support) ∧ (∀ w ∈ q.support, w ∈ S ∪ B) := by
  suffices h : ∀ n : ℕ, ∀ (a : ℕ) (p : G.Walk a v), p.length ≤ n →
      (∀ w ∈ p.support, w ∈ VG) → a ∈ S →
      ∃ s, s ∈ S ∧ ∃ q : G.Walk s v,
        (∀ w ∈ q.support, w ∈ p.support) ∧ (∀ w ∈ q.support, w ∈ S ∪ B) from
    h p.length u p le_rfl hpVG hu
  intro n
  induction n with
  | zero =>
    intro a p hlen _ haS
    cases p with
    | nil =>
      exact ⟨v, haS, .nil, fun _ h => h, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw ▸ Finset.mem_union_left _ haS⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a p hlen hpVG haS
    cases p with
    | nil =>
      exact ⟨v, haS, .nil, fun _ h => h, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw ▸ Finset.mem_union_left _ haS⟩
    | @cons a b _ hab rest =>
      have hrestVG : ∀ w ∈ rest.support, w ∈ VG := fun w hw => hpVG w (List.mem_cons_of_mem a hw)
      have hrest_len : rest.length ≤ n := by simp at hlen; omega
      by_cases hhit : ∃ x ∈ rest.support, x ∈ S
      · obtain ⟨x, hxsupp, hxS⟩ := hhit
        let r := rest.dropUntil x hxsupp
        have hr_len : r.length ≤ n :=
          le_trans (SimpleGraph.Walk.length_dropUntil_le_length rest hxsupp) hrest_len
        have hrVG : ∀ w ∈ r.support, w ∈ VG := fun w hw =>
          hrestVG w (SimpleGraph.Walk.support_dropUntil_subset_support rest hxsupp hw)
        obtain ⟨s, hsS, q, hqsupp, hqSB⟩ := ih x r hr_len hrVG hxS
        exact ⟨s, hsS, q, fun w hw => List.mem_cons_of_mem a
          (SimpleGraph.Walk.support_dropUntil_subset_support rest hxsupp (hqsupp w hw)), hqSB⟩
      · push Not at hhit
        refine ⟨a, haS, SimpleGraph.Walk.cons hab rest, fun _ h => h, fun w hw => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact Finset.mem_union_left _ haS
        · have hwVG : w ∈ VG := hrestVG w hw
          rw [← hsep.1] at hwVG
          rcases Finset.mem_union.mp hwVG with hwAS | hwB
          · rcases Finset.mem_union.mp hwAS with hwA | hwS
            · exfalso
              rcases Finset.mem_union.mp hv with hvS | hvB
              · exact hhit v rest.end_mem_support hvS
              · let q' := rest.dropUntil w hw
                have hq'VG : ∀ z ∈ q'.support, z ∈ VG := fun z hz =>
                  hrestVG z (SimpleGraph.Walk.support_dropUntil_subset_support rest hw hz)
                obtain ⟨z, hzsupp, hzS⟩ := walk_meets_sep_of_tripleSep hsep q' hq'VG hwA hvB
                exact hhit z (SimpleGraph.Walk.support_dropUntil_subset_support rest hw hzsupp) hzS
            · exact Finset.mem_union_left _ hwS
          · exact Finset.mem_union_right _ hwB

/-- When `(A, S, B)` is a separation of `(G, VG)` and `S` is linked into `R ⊆ S ∪ B` in `G[VG]`,
there exist `|S|` pairwise vertex-disjoint paths in `G[S ∪ B]` from `S` to `R`. -/
theorem exists_disjoint_paths_in_sep {G : SimpleGraph ℕ} {VG A S B R : Finset ℕ}
    (hsep : IsTripleSeparation G VG A S B) (hR : R ⊆ S ∪ B)
    (hlinked : IsLinked G VG S R) :
    ∃ P : Fin S.card → SimpleXYPath G (S ∪ B) S R,
      (∀ i j : Fin S.card, i ≠ j → ∀ w, w ∈ (P i).walk.support → w ∉ (P j).walk.support) ∧
      (∀ s ∈ S, ∃ i : Fin S.card, (P i).start = s) := by
  have hSB_VG : S ∪ B ⊆ VG := by
    rw [← hsep.1]
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  obtain ⟨P, hdisj⟩ := menger_simpleGraph_in (G := G) (V := S ∪ B) (X₁ := S) (X₂ := R)
    (k := S.card) (fun K hK => by
      refine hlinked K ⟨hK.1.trans hSB_VG, fun u hu v hv p hpVG => ?_⟩
      obtain ⟨s, hsS, q, hqsupp, hqSB⟩ :=
        exists_suffix_in_union_of_tripleSep hsep p hpVG hu (hR hv)
      obtain ⟨w, hw, hwK⟩ := hK.2 s hsS v hv q hqSB
      exact ⟨w, hqsupp w hw, hwK⟩)
  refine ⟨P, hdisj, ?_⟩
  -- `i ↦ ⟨(P i).start, (P i).start_mem⟩` is an injection `Fin S.card → S`, hence surjective!
  let f : Fin S.card → ↥S := fun i => ⟨(P i).start, (P i).start_mem⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hst : (P i).start = (P j).start := congrArg Subtype.val hij
    have hsupp_j : (P i).start ∈ (P j).walk.support := by
      rw [hst]
      exact (P j).walk.start_mem_support
    exact hdisj i j hne (P i).start (P i).walk.start_mem_support hsupp_j
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  intro s hs
  obtain ⟨i, hi⟩ := hf_bij.2 ⟨s, hs⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- For any walk `q` in `G[VG]` between `a ∈ X` and `b ∈ X`, `a` and `b` are reachable from each
other in `(torso G VG X).induce {w | w ∈ q.support ∧ w ∈ X}`. -/
private lemma torso_reachable_along_walk {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {a b : ℕ} (q : G.Walk a b) (hqVG : ∀ w ∈ q.support, w ∈ VG)
    (haX : a ∈ X) (hbX : b ∈ X) :
    ((torso G VG X).induce {w : ℕ | w ∈ q.support ∧ w ∈ X}).Reachable
      ⟨a, q.start_mem_support, haX⟩ ⟨b, q.end_mem_support, hbX⟩ := by
  suffices h : ∀ n : ℕ, ∀ (u v : ℕ) (p : G.Walk u v), p.length ≤ n →
      (∀ w ∈ p.support, w ∈ VG) → (hu : u ∈ X) → (hv : v ∈ X) →
      ((torso G VG X).induce {w : ℕ | w ∈ p.support ∧ w ∈ X}).Reachable
        ⟨u, p.start_mem_support, hu⟩ ⟨v, p.end_mem_support, hv⟩ from
    h q.length a b q le_rfl hqVG haX hbX
  intro n
  induction n with
  | zero =>
    intro u v p hlen _ hu hv
    cases p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v p hlen hpVG hu hv
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · by_cases hint : ∃ w ∈ p.support, w ∈ X ∧ w ≠ u ∧ w ≠ v
      · obtain ⟨w, hwsupp, hwX, hwu, hwv⟩ := hint
        let p₁ := p.takeUntil w hwsupp
        let p₂ := p.dropUntil w hwsupp
        have hlen_sum : p₁.length + p₂.length = p.length := by
          have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hwsupp)
          rw [SimpleGraph.Walk.length_append] at this
          exact this
        have hp₁_pos : 0 < p₁.length := by
          cases h1 : p₁ with
          | nil => exact absurd rfl hwu
          | cons _ _ => simp
        have hp₂_pos : 0 < p₂.length := by
          cases h2 : p₂ with
          | nil => exact absurd rfl hwv
          | cons _ _ => simp
        have hp₁_le : p₁.length ≤ n := by omega
        have hp₂_le : p₂.length ≤ n := by omega
        have hp₁_sub : ∀ z ∈ p₁.support, z ∈ p.support := fun z hz =>
          SimpleGraph.Walk.support_takeUntil_subset_support p hwsupp hz
        have hp₂_sub : ∀ z ∈ p₂.support, z ∈ p.support := fun z hz =>
          SimpleGraph.Walk.support_dropUntil_subset_support p hwsupp hz
        have hr₁ := ih u w p₁ hp₁_le (fun z hz => hpVG z (hp₁_sub z hz)) hu hwX
        have hr₂ := ih w v p₂ hp₂_le (fun z hz => hpVG z (hp₂_sub z hz)) hwX hv
        let emb₁ : (torso G VG X).induce {z | z ∈ p₁.support ∧ z ∈ X} →g
            (torso G VG X).induce {z | z ∈ p.support ∧ z ∈ X} :=
          ⟨fun x => ⟨x.1, hp₁_sub x.1 x.2.1, x.2.2⟩, fun hadj => hadj⟩
        let emb₂ : (torso G VG X).induce {z | z ∈ p₂.support ∧ z ∈ X} →g
            (torso G VG X).induce {z | z ∈ p.support ∧ z ∈ X} :=
          ⟨fun x => ⟨x.1, hp₂_sub x.1 x.2.1, x.2.2⟩, fun hadj => hadj⟩
        exact (hr₁.map emb₁).trans (hr₂.map emb₂)
      · push Not at hint
        have hadj : (torso G VG X).Adj u v :=
          ⟨huv, hu, hv, p, hpVG, fun w hw hwX => by
            by_cases hwu : w = u
            · exact Or.inl hwu
            · exact Or.inr (hint w hw hwX hwu)⟩
        exact SimpleGraph.Adj.reachable hadj

/-- If `D` is a `RootedTD` of `torso G VG X` and `p` is a walk in `G[VG]` whose support meets `X`,
then `{t | ∃ w ∈ p.support, w ∈ D.bag t}` induces a connected subgraph of `D.tree.toSimpleGraph`
(`[KL22]`). -/
lemma connected_bags_meeting_walk {V : Type*}
    {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD (torso G VG X) X)
    {u v : ℕ} (p : G.Walk u v) (hpVG : ∀ w ∈ p.support, w ∈ VG)
    {w₀ : ℕ} (hw₀ : w₀ ∈ p.support) (hw₀X : w₀ ∈ X) :
    (D.tree.toSimpleGraph.induce {t : V | ∃ w ∈ p.support, w ∈ D.bag t}).Connected := by
  let S : Set V := {t : V | ∃ w ∈ p.support, w ∈ D.bag t}
  -- Helper: any two bags containing the same vertex `w ∈ p.support ∩ X` are reachable in `T[S]`.
  have hsame : ∀ {w : ℕ} (hwp : w ∈ p.support) (hwX : w ∈ X)
      {t₁ t₂ : V} (ht₁ : w ∈ D.bag t₁) (ht₂ : w ∈ D.bag t₂),
      (D.tree.toSimpleGraph.induce S).Reachable
        ⟨t₁, w, hwp, ht₁⟩ ⟨t₂, w, hwp, ht₂⟩ := by
    intro w hwp hwX t₁ t₂ ht₁ ht₂
    have hconn := (hD.2.2.2 w hwX).preconnected ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    let emb : D.tree.toSimpleGraph.induce {t : V | w ∈ D.bag t} →g
        D.tree.toSimpleGraph.induce S :=
      ⟨fun x => ⟨x.1, w, hwp, x.2⟩, fun hadj => hadj⟩
    exact hconn.map emb
  -- Helper: if `a, b ∈ p.support ∩ X` are reachable in `(torso G VG X)[p.support ∩ X]`, then
  -- any bag containing `a` is reachable in `T[S]` from any bag containing `b`.
  have hstep : ∀ {a b : {w : ℕ // w ∈ p.support ∧ w ∈ X}},
      ((torso G VG X).induce {w : ℕ | w ∈ p.support ∧ w ∈ X}).Reachable a b →
      ∀ {ta tb : V} (hta : a.1 ∈ D.bag ta) (htb : b.1 ∈ D.bag tb),
      (D.tree.toSimpleGraph.induce S).Reachable
        ⟨ta, a.1, a.2.1, hta⟩ ⟨tb, b.1, b.2.1, htb⟩ := by
    intro a b hr
    rcases hr with ⟨w_walk⟩
    induction w_walk with
    | @nil x =>
      intro ta tb hta htb
      exact hsame x.2.1 x.2.2 hta htb
    | @cons x y z hxy rest ih =>
      intro ta tb hta htb
      obtain ⟨tm, hxm, hym⟩ := hD.2.2.1 x.1 x.2.2 y.1 y.2.2 hxy
      have h1 : (D.tree.toSimpleGraph.induce S).Reachable
          ⟨ta, x.1, x.2.1, hta⟩ ⟨tm, x.1, x.2.1, hxm⟩ :=
        hsame x.2.1 x.2.2 hta hxm
      have h2 : (D.tree.toSimpleGraph.induce S).Reachable
          ⟨tm, y.1, y.2.1, hym⟩ ⟨tb, z.1, z.2.1, htb⟩ :=
        ih hym htb
      exact h1.trans h2
  obtain ⟨t₀, ht₀⟩ := hD.2.1 w₀ hw₀X
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨t₀, w₀, hw₀, ht₀⟩⟩ }
  rcases x with ⟨tx, a, hap, hata⟩
  rcases y with ⟨ty, b, hbp, hbtb⟩
  have haX : a ∈ X := hD.1 tx hata
  have hbX : b ∈ X := hD.1 ty hbtb
  -- `a` and `b` are connected by a subwalk of `p` (or `p.reverse`), hence reachable in `torso[p ∩ X]`.
  let pa := p.dropUntil a hap
  have hpa_sub : ∀ z ∈ pa.support, z ∈ p.support := fun z hz =>
    SimpleGraph.Walk.support_dropUntil_subset_support p hap hz
  have hreach_ab : ((torso G VG X).induce {w : ℕ | w ∈ p.support ∧ w ∈ X}).Reachable
      ⟨a, hap, haX⟩ ⟨b, hbp, hbX⟩ := by
    by_cases hbpa : b ∈ pa.support
    · let q := pa.takeUntil b hbpa
      have hq_sub : ∀ z ∈ q.support, z ∈ p.support := fun z hz =>
        hpa_sub z (SimpleGraph.Walk.support_takeUntil_subset_support pa hbpa hz)
      have hr := torso_reachable_along_walk q (fun z hz => hpVG z (hq_sub z hz)) haX hbX
      let emb : (torso G VG X).induce {w | w ∈ q.support ∧ w ∈ X} →g
          (torso G VG X).induce {w | w ∈ p.support ∧ w ∈ X} :=
        ⟨fun z => ⟨z.1, hq_sub z.1 z.2.1, z.2.2⟩, fun h => h⟩
      exact hr.map emb
    · -- `b` appears before `a` in `p`, so `b` appears in `p.takeUntil a hap`!
      have hbtake : b ∈ (p.takeUntil a hap).support := by
        have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p hap)
        rw [SimpleGraph.Walk.support_append] at hspec
        rw [← hspec, List.mem_append] at hbp
        rcases hbp with h | h
        · exact h
        · exact absurd (List.mem_of_mem_tail h) hbpa
      let q := (p.takeUntil a hap).dropUntil b hbtake
      have hq_sub : ∀ z ∈ q.support, z ∈ p.support := fun z hz =>
        SimpleGraph.Walk.support_takeUntil_subset_support p hap
          (SimpleGraph.Walk.support_dropUntil_subset_support _ hbtake hz)
      have hr := torso_reachable_along_walk q (fun z hz => hpVG z (hq_sub z hz)) hbX haX
      let emb : (torso G VG X).induce {w | w ∈ q.support ∧ w ∈ X} →g
          (torso G VG X).induce {w | w ∈ p.support ∧ w ∈ X} :=
        ⟨fun z => ⟨z.1, hq_sub z.1 z.2.1, z.2.2⟩, fun h => h⟩
      exact (hr.map emb).symm
  exact hstep hreach_ab hata hbtb

/-- First hit of `X` along a walk `p` ending in `X`: produces a prefix of `p` from `u` to some
`z ∈ p.support ∩ X` whose vertices other than `z` all avoid `X`. -/
private lemma walk_first_hit_X {G : SimpleGraph ℕ} {X : Finset ℕ} {u v : ℕ}
    (p : G.Walk u v) (hv : v ∈ X) :
    ∃ (z : ℕ) (q : G.Walk u z), z ∈ p.support ∧ z ∈ X ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧
      (∀ w ∈ q.support, w ∈ X → w = z) := by
  induction p with
  | nil =>
    exact ⟨_, .nil, SimpleGraph.Walk.start_mem_support _, hv, fun _ h => h, fun w hw _ => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw⟩
  | @cons a b c hab rest ih =>
    by_cases haX : a ∈ X
    · exact ⟨a, .nil, SimpleGraph.Walk.start_mem_support _, haX,
        fun w hw => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          rw [hw]
          exact SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hab rest),
        fun w hw _ => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
          exact hw⟩
    · obtain ⟨z, q, hzsupp, hzX, hqsupp, hqavoid⟩ := ih hv
      refine ⟨z, SimpleGraph.Walk.cons hab q, List.mem_cons_of_mem a hzsupp, hzX, ?_, ?_⟩
      · intro w hw
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact SimpleGraph.Walk.start_mem_support _
        · exact List.mem_cons_of_mem a (hqsupp w hw)
      · intro w hw hwX
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact absurd hwX haX
        · exact hqavoid w hw hwX

/-- If `x ∈ p.support` and `x ≠ u` for a walk `p : G.Walk u v`, then `x ∈ p.support.tail`. -/
private lemma mem_support_tail_of_ne_start {G : SimpleGraph ℕ} {u v x : ℕ}
    (p : G.Walk u v) (hx : x ∈ p.support) (hne : x ≠ u) : x ∈ p.support.tail := by
  cases p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact absurd hx hne
  | cons _ rest =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact absurd rfl hne
    · simpa [SimpleGraph.Walk.support_cons] using hrest

/-! ## Lemma 4.8: Pulling Lemma (`[KL22, Lemma 4.8]` / `[Dyn2023, Lemma 4.8]`) -/

/-- **Lemma 4.8 (Pulling Lemma)** (`[KL22, Lemma 4.8]`, `arXiv:2211.07154v2`; cited as
`[Dyn2023, Lemma 4.8]`, `lem:pulling-lemma`):

Let `G` be a graph on `VG`, `X ⊆ VG`, and `D` a rooted tree decomposition of `torso_G(X)`.
Let `(A, S, B)` be a separation of `(G, VG)` and `r` a node of `D.tree` such that `S` is linked
into `D.bag r ∩ (S ∪ B)` in `(G, VG)`. Set `X' := (X ∩ A) ∪ S`.
Then there exists a rooted tree decomposition `D'` of `torso_G(X')` such that:
1. `D'.tree = D.tree`,
2. `|D'.bag t| ≤ |D.bag t|` for every node `t` (in particular, width does not increase), and
3. `S ⊆ D'.bag r`. -/
theorem lemma_4_8 {V : Type*}
    {G : SimpleGraph ℕ} {VG X A S B : Finset ℕ}
    (hXVG : X ⊆ VG)
    {D : RootedTD V} (hD : D.IsRootedTD (torso G VG X) X)
    (hsep : IsTripleSeparation G VG A S B)
    (r : V) (hlinked : IsLinked G VG S (D.bag r ∩ (S ∪ B))) :
    let X' := (X ∩ A) ∪ S
    ∃ D' : RootedTD V,
      D'.tree = D.tree ∧
      (∀ t : V, (D'.bag t).card ≤ (D.bag t).card) ∧
      S ⊆ D'.bag r ∧
      D'.IsRootedTD (torso G VG X') X' := by
  classical
  intro X'
  obtain ⟨P, hdisj, hsurj⟩ :=
    exists_disjoint_paths_in_sep hsep Finset.inter_subset_right hlinked
  let pulled (t : V) : Finset (Fin S.card) :=
    Finset.univ.filter fun i : Fin S.card => ∃ w ∈ (P i).walk.support, w ∈ D.bag t
  let D' : RootedTD V :=
    { tree := D.tree
      bag := fun t => (D.bag t \ (S ∪ B)) ∪ (pulled t).image (fun i => (P i).start) }
  have hmem_bag' : ∀ t v, v ∈ D'.bag t ↔
      (v ∈ D.bag t ∧ v ∉ S ∪ B) ∨
      ∃ i : Fin S.card, (∃ w ∈ (P i).walk.support, w ∈ D.bag t) ∧ (P i).start = v := by
    intro t v
    simp [D', pulled]
  refine ⟨D', rfl, ?_, ?_, ?_⟩
  · -- (2) Bag size bound: `|D'.bag t| ≤ |D.bag t|`.
    intro t
    have hhit : ∀ i : {j : Fin S.card // j ∈ pulled t},
        ∃ w : ℕ, w ∈ (P i.1).walk.support ∧ w ∈ D.bag t := by
      intro i
      exact (Finset.mem_filter.mp i.2).2
    choose f hf_supp hf_bag using hhit
    have hf_in : ∀ i : {j : Fin S.card // j ∈ pulled t}, f i ∈ D.bag t ∩ (S ∪ B) := fun i =>
      Finset.mem_inter.mpr ⟨hf_bag i, (P i.1).inV (f i) (hf_supp i)⟩
    have hf_inj : Function.Injective (fun i : {j : Fin S.card // j ∈ pulled t} =>
        (⟨f i, hf_in i⟩ : ↥(D.bag t ∩ (S ∪ B)))) := by
      intro i j hij
      by_contra hne
      have hne1 : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
      have hfeq : f i = f j := congrArg Subtype.val hij
      exact hdisj i.1 j.1 hne1 (f i) (hf_supp i) (hfeq ▸ hf_supp j)
    have hcard_pulled : (pulled t).card ≤ (D.bag t ∩ (S ∪ B)).card := by
      have h := Fintype.card_le_of_injective _ hf_inj
      simpa using h
    have hcard_img : ((pulled t).image (fun i => (P i).start)).card ≤ (pulled t).card :=
      Finset.card_image_le
    have hcard_u : (D'.bag t).card ≤
        (D.bag t \ (S ∪ B)).card + ((pulled t).image (fun i => (P i).start)).card :=
      Finset.card_union_le _ _
    have hsplit : (D.bag t \ (S ∪ B)).card + (D.bag t ∩ (S ∪ B)).card = (D.bag t).card :=
      Finset.card_sdiff_add_card_inter (D.bag t) (S ∪ B)
    omega
  · -- (3) `S ⊆ D'.bag r`.
    intro s hs
    obtain ⟨i, hi⟩ := hsurj s hs
    exact (hmem_bag' r s).mpr (Or.inr ⟨i, ⟨(P i).finish, (P i).walk.end_mem_support,
      (Finset.mem_inter.mp (P i).finish_mem).1⟩, hi⟩)
  · -- (4) `D'.IsRootedTD (torso G VG X') X'`.
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Bags ⊆ `X'`.
      intro t v hv
      rcases (hmem_bag' t v).mp hv with ⟨hvt, hvNotSB⟩ | ⟨i, _, rfl⟩
      · have hvX : v ∈ X := hD.1 t hvt
        have hvVG : v ∈ VG := hXVG hvX
        rw [← hsep.1] at hvVG
        have hvA : v ∈ A := by
          rcases Finset.mem_union.mp hvVG with hvAS | hvB
          · rcases Finset.mem_union.mp hvAS with hvA | hvS
            · exact hvA
            · exact absurd (Finset.mem_union_left _ hvS) hvNotSB
          · exact absurd (Finset.mem_union_right _ hvB) hvNotSB
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX, hvA⟩)
      · exact Finset.mem_union_right _ (P i).start_mem
    · -- Vertex condition.
      intro v hvX'
      rcases Finset.mem_union.mp hvX' with hvXA | hvS
      · obtain ⟨hvX, hvA⟩ := Finset.mem_inter.mp hvXA
        obtain ⟨t, hvt⟩ := hD.2.1 v hvX
        have hvNotSB : v ∉ S ∪ B := by
          intro h
          rcases Finset.mem_union.mp h with hvS | hvB
          · exact Finset.disjoint_left.mp hsep.2.1 hvA hvS
          · exact Finset.disjoint_left.mp hsep.2.2.2.1 hvA hvB
        exact ⟨t, (hmem_bag' t v).mpr (Or.inl ⟨hvt, hvNotSB⟩)⟩
      · obtain ⟨i, hi⟩ := hsurj v hvS
        exact ⟨r, (hmem_bag' r v).mpr (Or.inr ⟨i, ⟨(P i).finish, (P i).walk.end_mem_support,
          (Finset.mem_inter.mp (P i).finish_mem).1⟩, hi⟩)⟩
    · -- Edge condition (`[KL22]`).
      intro u huX' v hvX' hadj
      rcases hadj with ⟨huv, _, _, q0, hq0VG, hq0int⟩
      -- Replace `q0` by a simple path `q := q0.toPath.1` (still in `VG`, internally disjoint from `X'`).
      let q := q0.toPath.1
      have hq_path : q.IsPath := q0.toPath.2
      have hqVG : ∀ w ∈ q.support, w ∈ VG := fun w hw => hq0VG w (q0.support_toPath_subset_support hw)
      have hqint : ∀ w ∈ q.support, w ∈ X' → w = u ∨ w = v :=
        fun w hw hwX' => hq0int w (q0.support_toPath_subset_support hw) hwX'
      have hS_bag'_r : ∀ s ∈ S, s ∈ D'.bag r := by
        intro s hs
        obtain ⟨i, hi⟩ := hsurj s hs
        exact (hmem_bag' r s).mpr (Or.inr ⟨i, ⟨(P i).finish, (P i).walk.end_mem_support,
          (Finset.mem_inter.mp (P i).finish_mem).1⟩, hi⟩)
      -- Helper: if `x ∈ A`, then `x ∉ S ∪ B`.
      have hA_notSB : ∀ x ∈ A, x ∉ S ∪ B := fun x hx h => by
        rcases Finset.mem_union.mp h with hS | hB
        · exact Finset.disjoint_left.mp hsep.2.1 hx hS
        · exact Finset.disjoint_left.mp hsep.2.2.2.1 hx hB
      -- Case 1: both `u, v ∈ S`.
      by_cases hbothS : u ∈ S ∧ v ∈ S
      · exact ⟨r, hS_bag'_r u hbothS.1, hS_bag'_r v hbothS.2⟩
      · -- Check that NO internal vertex of `q` lies in `B`:
        have hnoB : ∀ w ∈ q.support, w ≠ u → w ≠ v → w ∉ B := by
          intro w hw hwu hwv hwB
          -- Either `u ∈ A` or `v ∈ A` (since `¬(u ∈ S ∧ v ∈ S)` and `u, v ∈ (X ∩ A) ∪ S`).
          have horA : u ∈ A ∨ v ∈ A := by
            rcases Finset.mem_union.mp huX' with huXA | huS
            · exact Or.inl (Finset.mem_inter.mp huXA).2
            · rcases Finset.mem_union.mp hvX' with hvXA | hvS
              · exact Or.inr (Finset.mem_inter.mp hvXA).2
              · exact absurd ⟨huS, hvS⟩ hbothS
          rcases horA with huA | hvA
          · let q1 := q.takeUntil w hw
            have hq1_sub : ∀ z ∈ q1.support, z ∈ q.support := fun z hz =>
              SimpleGraph.Walk.support_takeUntil_subset_support q hw hz
            obtain ⟨z, hz1, hzS⟩ := walk_meets_sep_of_tripleSep hsep q1
              (fun z hz => hqVG z (hq1_sub z hz)) huA hwB
            rcases hqint z (hq1_sub z hz1) (Finset.mem_union_right _ hzS) with hzu | hzv
            · exact Finset.disjoint_left.mp hsep.2.1 huA (hzu ▸ hzS)
            · -- `v ∈ q1.support`, so `v` occurs before `w` in `q`, contradicting `q.IsPath` and `w ≠ v`!
              have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec q hw)
              rw [SimpleGraph.Walk.support_append] at hspec
              have hnodup : q.support.Nodup := hq_path.support_nodup
              rw [← hspec] at hnodup
              have hlast : v ∈ (q.dropUntil w hw).support.tail :=
                mem_support_tail_of_ne_start (q.dropUntil w hw)
                  (SimpleGraph.Walk.end_mem_support _) hwv.symm
              have hv_take : v ∈ (q.takeUntil w hw).support := by
                change z ∈ (q.takeUntil w hw).support at hz1
                rw [hzv] at hz1
                exact hz1
              exact (List.nodup_append.mp hnodup).2.2 v hv_take v hlast rfl
          · let q2 := (q.dropUntil w hw).reverse
            have hq2_sub : ∀ z ∈ q2.support, z ∈ q.support := fun z hz => by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
              exact SimpleGraph.Walk.support_dropUntil_subset_support q hw hz
            obtain ⟨z, hz2, hzS⟩ := walk_meets_sep_of_tripleSep hsep q2
              (fun z hz => hqVG z (hq2_sub z hz)) hvA hwB
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz2
            rcases hqint z (SimpleGraph.Walk.support_dropUntil_subset_support q hw hz2)
                (Finset.mem_union_right _ hzS) with hzu | hzv
            · -- `u ∈ (q.dropUntil w hw).support` with `w ≠ u`, contradicting `q.IsPath`!
              have hspec := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec q hw)
              rw [SimpleGraph.Walk.support_append] at hspec
              have hnodup : q.support.Nodup := hq_path.support_nodup
              rw [← hspec] at hnodup
              have hu_take : u ∈ (q.takeUntil w hw).support :=
                SimpleGraph.Walk.start_mem_support _
              have hu_tail : u ∈ (q.dropUntil w hw).support.tail :=
                mem_support_tail_of_ne_start (q.dropUntil w hw) (hzu ▸ hz2) hwu.symm
              exact (List.nodup_append.mp hnodup).2.2 u hu_take u hu_tail rfl
            · exact Finset.disjoint_left.mp hsep.2.1 hvA (hzv ▸ hzS)
        -- Hence every internal vertex of `q` avoids `X` (it lies in `A \ X`).
        have hq_noX_int : ∀ w ∈ q.support, w ≠ u → w ≠ v → w ∉ X := by
          intro w hw hwu hwv hwX
          have hwNotS : w ∉ S := fun hwS => by
            rcases hqint w hw (Finset.mem_union_right _ hwS) with rfl | rfl
            · exact hwu rfl
            · exact hwv rfl
          have hwNotB : w ∉ B := hnoB w hw hwu hwv
          have hwVG : w ∈ VG := hqVG w hw
          rw [← hsep.1] at hwVG
          have hwA : w ∈ A := by
            rcases Finset.mem_union.mp hwVG with hwAS | hwB
            · rcases Finset.mem_union.mp hwAS with hwA | hwS
              · exact hwA
              · exact absurd hwS hwNotS
            · exact absurd hwB hwNotB
          rcases hqint w hw (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwX, hwA⟩)) with rfl | rfl
          · exact hwu rfl
          · exact hwv rfl
        -- Helper for the symmetric case: one endpoint `s ∈ S`, the other `a ∈ X ∩ A`.
        have hcross : ∀ {s a : ℕ}, s ∈ S → a ∈ X ∩ A →
            ∀ (p : G.Walk s a), (∀ w ∈ p.support, w ∈ VG) →
              (∀ w ∈ p.support, w ≠ s → w ≠ a → w ∉ X) →
              ∃ t : V, s ∈ D'.bag t ∧ a ∈ D'.bag t := by
          intro s a hsS haXA p hpVG hp_noX
          obtain ⟨haX, haA⟩ := Finset.mem_inter.mp haXA
          obtain ⟨i, hi⟩ := hsurj s hsS
          have hfinX : (P i).finish ∈ X := hD.1 r (Finset.mem_inter.mp (P i).finish_mem).1
          -- Find the first vertex `z` of `P i` belonging to `X`.
          obtain ⟨z, pref, hzsupp, hzX, hpref_supp, hpref_avoid⟩ :=
            walk_first_hit_X (P i).walk hfinX
          have hzSB : z ∈ S ∪ B := (P i).inV z hzsupp
          have hza : z ≠ a := fun h => hA_notSB a haA (h ▸ hzSB)
          -- Construct walk from `z` to `a` internally disjoint from `X`!
          have htorso_za : (torso G VG X).Adj z a := by
            by_cases hsX : s ∈ X
            · -- Then `z = s` (`pref = .nil`) and `p` itself is internally disjoint from `X`!
              have hzs : z = s := by
                have := hpref_avoid (P i).start pref.start_mem_support (hi.symm ▸ hsX)
                exact (hi.symm.trans this).symm
              subst hzs
              exact ⟨hza, hzX, haX, p, hpVG, fun w hw hwX => by
                by_cases h1 : w = z
                · exact Or.inl h1
                · exact Or.inr (by_contra fun h2 => hp_noX w hw h1 h2 hwX)⟩
            · -- `s ∉ X`, so concatenate `pref.reverse` (from `z` to `(P i).start = s`) with `p`!
              let pref' : G.Walk s z := hi ▸ pref
              have hpref'_supp : ∀ w ∈ pref'.support, w ∈ pref.support := by
                cases hi; intro w hw; exact hw
              let w_za : G.Walk z a := pref'.reverse.append p
              refine ⟨hza, hzX, haX, w_za, ?_, ?_⟩
              · intro w hw
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
                rcases hw with hw1 | hw2
                · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
                  have hwSB := (P i).inV w (hpref_supp w (hpref'_supp w hw1))
                  rw [← hsep.1]
                  rcases Finset.mem_union.mp hwSB with h | h
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                  · exact Finset.mem_union_right _ h
                · exact hpVG w (List.mem_of_mem_tail hw2)
              · intro w hw hwX
                rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
                rcases hw with hw1 | hw2
                · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
                  exact Or.inl (hpref_avoid w (hpref'_supp w hw1) hwX)
                · have hwp : w ∈ p.support := List.mem_of_mem_tail hw2
                  by_cases hws : w = s
                  · exact absurd (hws ▸ hwX) hsX
                  · exact Or.inr (by_contra fun hwa => hp_noX w hwp hws hwa hwX)
          obtain ⟨t, hzt, hat⟩ := hD.2.2.1 z hzX a haX htorso_za
          exact ⟨t, (hmem_bag' t s).mpr (Or.inr ⟨i, ⟨z, hzsupp, hzt⟩, hi⟩),
            (hmem_bag' t a).mpr (Or.inl ⟨hat, hA_notSB a haA⟩)⟩
        rcases Finset.mem_union.mp huX' with huXA | huS
        · rcases Finset.mem_union.mp hvX' with hvXA | hvS
          · -- Both `u, v ∈ X ∩ A`: `q` is internally disjoint from `X`, so `(torso G VG X).Adj u v`.
            obtain ⟨huX, huA⟩ := Finset.mem_inter.mp huXA
            obtain ⟨hvX, hvA⟩ := Finset.mem_inter.mp hvXA
            have htorso : (torso G VG X).Adj u v :=
              ⟨huv, huX, hvX, q, hqVG, fun w hw hwX => by
                by_cases h1 : w = u
                · exact Or.inl h1
                · exact Or.inr (by_contra fun h2 => hq_noX_int w hw h1 h2 hwX)⟩
            obtain ⟨t, hut, hvt⟩ := hD.2.2.1 u huX v hvX htorso
            exact ⟨t, (hmem_bag' t u).mpr (Or.inl ⟨hut, hA_notSB u huA⟩),
              (hmem_bag' t v).mpr (Or.inl ⟨hvt, hA_notSB v hvA⟩)⟩
          · -- `u ∈ X ∩ A`, `v ∈ S`: use `hcross` on `q.reverse`.
            obtain ⟨t, hvt, hut⟩ := hcross hvS huXA q.reverse
              (fun w hw => hqVG w (by simpa using hw))
              (fun w hw hwv hwu => hq_noX_int w (by simpa using hw) hwu hwv)
            exact ⟨t, hut, hvt⟩
        · rcases Finset.mem_union.mp hvX' with hvXA | hvS
          · -- `u ∈ S`, `v ∈ X ∩ A`: use `hcross` on `q`.
            exact hcross huS hvXA q hqVG hq_noX_int
          · exact absurd ⟨huS, hvS⟩ hbothS
    · -- Connectedness condition (`[KL22]`).
      intro v hvX'
      rcases Finset.mem_union.mp hvX' with hvXA | hvS
      · obtain ⟨hvX, hvA⟩ := Finset.mem_inter.mp hvXA
        have hvNotSB : v ∉ S ∪ B := fun h => by
          rcases Finset.mem_union.mp h with hS | hB
          · exact Finset.disjoint_left.mp hsep.2.1 hvA hS
          · exact Finset.disjoint_left.mp hsep.2.2.2.1 hvA hB
        have hset_eq : ({t : V | v ∈ D'.bag t} : Set V) = {t : V | v ∈ D.bag t} := by
          ext t
          simp only [Set.mem_ofPred_eq, hmem_bag']
          constructor
          · rintro (⟨hvt, _⟩ | ⟨i, _, hi⟩)
            · exact hvt
            · exact absurd (Finset.mem_union_left _ (hi ▸ (P i).start_mem)) hvNotSB
          · intro hvt
            exact Or.inl ⟨hvt, hvNotSB⟩
        change (D.tree.toSimpleGraph.induce {t : V | v ∈ D'.bag t}).Connected
        rw [hset_eq]
        exact hD.2.2.2 v hvX
      · obtain ⟨i, hi⟩ := hsurj v hvS
        have hset_eq : ({t : V | v ∈ D'.bag t} : Set V) =
            {t : V | ∃ w ∈ (P i).walk.support, w ∈ D.bag t} := by
          ext t
          simp only [Set.mem_ofPred_eq, hmem_bag']
          constructor
          · rintro (⟨_, hvNotSB⟩ | ⟨j, hjt, hj⟩)
            · exact absurd (Finset.mem_union_left _ hvS) hvNotSB
            · have hij : j = i := by
                by_contra hne
                exact hdisj j i hne v (hj ▸ (P j).walk.start_mem_support)
                  (hi ▸ (P i).walk.start_mem_support)
              exact hij ▸ hjt
          · intro hit
            exact Or.inr ⟨i, hit, hi⟩
        change (D.tree.toSimpleGraph.induce {t : V | v ∈ D'.bag t}).Connected
        rw [hset_eq]
        have hPiVG : ∀ w ∈ (P i).walk.support, w ∈ VG := fun w hw => by
          rw [← hsep.1]
          rcases Finset.mem_union.mp ((P i).inV w hw) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
        exact connected_bags_meeting_walk hD (P i).walk hPiVG
          (P i).walk.end_mem_support (hD.1 r (Finset.mem_inter.mp (P i).finish_mem).1)

end MinorDecomp.Dyn
