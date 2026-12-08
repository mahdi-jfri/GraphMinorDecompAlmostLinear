module

public import MinorDecomp.Flpsz.Section9Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 9 of `[FLPSZ]`: Claims 9.1–9.2, Lemmas 9.1–9.2 (Flat Walls & Wrapped Sequences)

This file formalizes the flat-wall irrelevant-vertex machinery of Section 9 of `[FLPSZ]` (Fomin,
Lokshtanov, Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`,
pp. 45–47), keeping exterior preservation outside the wrapped region at every step:

* `claim_9_1_forward`, `claim_9_1_backward`: **Claim 9.1** (p. 45), replacing a
  terminal-free flap `F` by a clique on its `≤ 3` ports (the reverse direction takes the first and
  last port visited).
* `CFlatDecomp.wrapBase`, `CFlatDecomp.wrapRegion`: the vertex region `U` in `G̃` inside `C_s` and
  the extended region `U_all` including all flaps touching `U`.
* `lemma_9_1`: **Lemma 9.1** (p. 45), irrelevance of any vertex `v ∈ InClosedInner (C 0)` for
  `Dis-Paths` with `T.length ≤ k` and `s = h (2 * k) + 1` concentric cycles in a normalized
  `C`-flat decomposition, preserving exterior vertices and edges outside `D.wrapRegion (C s)`.
* `PlaneGraph.unlabelVert`, `CFlatDecomp.deleteVert`: deleting a vertex `z ∈ V(G₀) \ V(C)` from a
  normalized `C`-flat decomposition without changing the underlying sphere map, preserving
  normalization and all real cycles avoiding `z`.
* `claim_9_2`: **Claim 9.2** (p. 46), irrelevance of any vertex set `Z ⊆ InStrictInner (C 0)`.
* `IsWrappedSeq`, `wrapSeqVerts`, `wrapSeqRegion`, and `lemma_9_2`: **Definition 9.3** and
  **Lemma 9.2** (p. 46), irrelevance of `⋃ Z_i` across a wrapped sequence of `(Z_i, C^i)` pairs,
  preserving exterior vertices and edges outside `wrapSeqRegion`.
-/

namespace MinorDecomp

/-! ## Walk-splitting, lifting, and bridging helpers -/

public section

/-- Lift a walk `w` from `G` to `H` whenever every edge of `w` is an edge of `H`. -/
def walk_lift_pred {G H : FinSimpleGraph} :
    ∀ {u v : ℕ} (w : G.adj.Walk u v),
      (∀ a b, s(a, b) ∈ w.edges → H.adj.Adj a b) → H.adj.Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons hab rest, hw =>
    .cons (hw _ _ (by simp [SimpleGraph.Walk.edges_cons]))
      (walk_lift_pred rest fun a b he => hw a b (by simp [SimpleGraph.Walk.edges_cons, he]))

theorem walk_lift_pred_support {G H : FinSimpleGraph} :
    ∀ {u v : ℕ} (w : G.adj.Walk u v) (hw : ∀ a b, s(a, b) ∈ w.edges → H.adj.Adj a b),
      (walk_lift_pred w hw).support = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, hw => by
    simp only [walk_lift_pred, SimpleGraph.Walk.support_cons]
    exact congrArg _ (walk_lift_pred_support rest _)

theorem walk_lift_pred_edges {G H : FinSimpleGraph} :
    ∀ {u v : ℕ} (w : G.adj.Walk u v) (hw : ∀ a b, s(a, b) ∈ w.edges → H.adj.Adj a b),
      (walk_lift_pred w hw).edges = w.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, hw => by
    simp only [walk_lift_pred, SimpleGraph.Walk.edges_cons]
    exact congrArg _ (walk_lift_pred_edges rest _)

theorem walk_lift_pred_isPath {G H : FinSimpleGraph} {u v : ℕ} (w : G.adj.Walk u v)
    (hw : ∀ a b, s(a, b) ∈ w.edges → H.adj.Adj a b) (hp : w.IsPath) :
    (walk_lift_pred w hw).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walk_lift_pred_support]
  exact hp.support_nodup

/-- Lift a `DisPathsSol` from `G` to `H` when all terminals lie in `H.verts` and all edges of
every path lie in `H`. -/
def DisPathsSol.lift_pred {G H : FinSimpleGraph} {T : List (ℕ × ℕ)} (P : DisPathsSol G T)
    (hT : ∀ t ∈ terminals T, t ∈ H.verts)
    (hE : ∀ (i : Fin T.length) (a b : ℕ), s(a, b) ∈ (P.path i).edges → H.adj.Adj a b) :
    DisPathsSol H T where
  path i := walk_lift_pred (P.path i) (hE i)
  terminals_in := hT
  isPath i := walk_lift_pred_isPath (P.path i) (hE i) (P.isPath i)
  intern_avoid_terminals i v hv := by
    rw [walk_lift_pred_support] at hv; exact P.intern_avoid_terminals i v hv
  intern_disjoint i j hij v hvi hvj := by
    rw [walk_lift_pred_support] at hvi hvj; exact P.intern_disjoint i j hij v hvi hvj
  edge_disjoint i j hij e hei hej := by
    rw [walk_lift_pred_edges] at hei hej; exact P.edge_disjoint i j hij e hei hej

theorem DisPathsSol.lift_pred_toGraph {G H : FinSimpleGraph} {T : List (ℕ × ℕ)} (P : DisPathsSol G T)
    (hT : ∀ t ∈ terminals T, t ∈ H.verts)
    (hE : ∀ (i : Fin T.length) (a b : ℕ), s(a, b) ∈ (P.path i).edges → H.adj.Adj a b) :
    (P.lift_pred hT hE).toGraph = P.toGraph := by
  ext v
  · simp [DisPathsSol.toGraph, DisPathsSol.lift_pred, walk_lift_pred_support]
  · simp [DisPathsSol.toGraph, DisPathsSol.lift_pred, walk_lift_pred_edges]

/-- Split a walk at its first vertex in `S`. -/
theorem walk_first_mem {G : FinSimpleGraph} (S : Finset ℕ) :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), (∃ x ∈ w.support, x ∈ S) →
      ∃ (u : ℕ) (_hu : u ∈ S) (p : G.adj.Walk a u) (r : G.adj.Walk u b),
        w = p.append r ∧ ∀ x ∈ p.support.dropLast, x ∉ S
  | a, _, .nil, ⟨x, hx, hxS⟩ => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨x, hxS, .nil, .nil, rfl, by simp⟩
  | a, _, .cons hab rest, h => by
    by_cases haS : a ∈ S
    · exact ⟨a, haS, .nil, .cons hab rest, rfl, by simp⟩
    · have hrest : ∃ x ∈ rest.support, x ∈ S := by
        rcases h with ⟨x, hx, hxS⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hxS haS
        · exact ⟨x, hx, hxS⟩
      obtain ⟨u, hu, p, r, hwr, hp⟩ := walk_first_mem S rest hrest
      refine ⟨u, hu, .cons hab p, r, by rw [hwr]; rfl, ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil,
          List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact haS
      · exact hp x hx

/-- Split a walk at its last vertex in `S`. -/
theorem walk_last_mem {G : FinSimpleGraph} (S : Finset ℕ) :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), (∃ x ∈ w.support, x ∈ S) →
      ∃ (v : ℕ) (_hv : v ∈ S) (l : G.adj.Walk a v) (q : G.adj.Walk v b),
        w = l.append q ∧ ∀ x ∈ q.support.tail, x ∉ S
  | a, _, .nil, ⟨x, hx, hxS⟩ => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨x, hxS, .nil, .nil, rfl, by simp⟩
  | a, _, .cons hab rest, h => by
    by_cases hrest : ∃ x ∈ rest.support, x ∈ S
    · obtain ⟨v, hv, l, q, hwr, hq⟩ := walk_last_mem S rest hrest
      exact ⟨v, hv, .cons hab l, q, by rw [hwr]; rfl, hq⟩
    · have haS : a ∈ S := by
        rcases h with ⟨x, hx, hxS⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hxS
        · exact absurd ⟨x, hx, hxS⟩ hrest
      refine ⟨a, haS, .nil, .cons hab rest, rfl, ?_⟩
      intro x hx hxS
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
      exact hrest ⟨x, hx, hxS⟩

/-- If no edge leaves `V \ (I ∪ S)` into `I`, a walk starting outside `I` whose `dropLast` avoids
`S` stays completely outside `I`. -/
theorem walk_no_I_of_no_S {G : FinSimpleGraph} {I S : Finset ℕ}
    (hsep : ∀ x y, G.adj.Adj x y → x ∉ I → y ∈ I → x ∈ S) :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), a ∉ I → (∀ x ∈ w.support.dropLast, x ∉ S) →
      ∀ x ∈ w.support, x ∉ I
  | a, _, .nil, ha, _, x, hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ ha
  | a, _, .cons hab rest, ha, hnoS, x, hx => by
    have ha_notS : a ∉ S := by
      apply hnoS a
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
      exact List.mem_cons_self
    have hb_notI : _ ∉ I := fun hb => ha_notS (hsep _ _ hab ha hb)
    have hrest_noS : ∀ y ∈ rest.support.dropLast, y ∉ S := fun y hy => by
      apply hnoS y
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
      exact List.mem_cons_of_mem _ hy
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact walk_no_I_of_no_S hsep rest hb_notI hrest_noS x hx

/-- Dual of `walk_no_I_of_no_S`: a walk ending outside `I` whose `tail` avoids `S` stays
completely outside `I`. -/
theorem walk_no_I_of_no_S_tail {G : FinSimpleGraph} {I S : Finset ℕ}
    (hsep : ∀ x y, G.adj.Adj x y → x ∉ I → y ∈ I → x ∈ S) :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), b ∉ I → (∀ x ∈ w.support.tail, x ∉ S) →
      ∀ x ∈ w.support, x ∉ I
  | _, b, .nil, hb, _, x, hx => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hb
  | a, b, .cons (v := c) hab rest, hb, hnoS, x, hx => by
    have hrest_noS : ∀ y ∈ rest.support.tail, y ∉ S := fun y hy => by
      apply hnoS y
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact List.mem_of_mem_tail hy
    have hrest_noI : ∀ y ∈ rest.support, y ∉ I :=
      walk_no_I_of_no_S_tail hsep rest hb hrest_noS
    have hnext_notI : c ∉ I := hrest_noI c rest.start_mem_support
    have hnext_notS : c ∉ S := by
      apply hnoS c
      rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact rest.start_mem_support
    have ha_notI : a ∉ I := fun ha => hnext_notS (hsep c a hab.symm hnext_notI ha)
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha_notI
    · exact hrest_noI x hx

/-- Any internal vertex of a simple path `w` is distinct from both endpoints of `w`. -/
theorem walk_mem_intern_ne_ends {G : FinSimpleGraph} {a b : ℕ} (w : G.adj.Walk a b)
    (hp : w.IsPath) {x : ℕ} (hx : x ∈ w.support.tail.dropLast) : x ≠ a ∧ x ≠ b := by
  have hnd := hp.support_nodup
  constructor
  · cases w with
    | nil => simp at hx
    | cons _ rest =>
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx
      exact fun h => hnd.1 (h ▸ List.mem_of_mem_dropLast hx)
  · have hdecomp : w.support = w.support.dropLast ++ [b] := by
      conv_lhs => rw [← List.dropLast_append_getLast w.support_ne_nil, w.getLast_support]
    rw [hdecomp, List.nodup_append] at hnd
    have hx_dl : x ∈ w.support.dropLast := by
      cases hws : w.support with
      | nil => exact absurd hws w.support_ne_nil
      | cons u tl =>
        rw [hws, List.tail_cons] at hx
        have htl_ne : tl ≠ [] := by intro h; rw [h] at hx; simp at hx
        rw [List.dropLast_cons_of_ne_nil htl_ne]
        exact List.mem_cons_of_mem _ hx
    intro h; exact hnd.2.2 x hx_dl b (List.mem_singleton.mpr rfl) h

/-- Every vertex of a walk `w` except its endpoints lies in `w.support.tail.dropLast`. -/
theorem mem_intern_of_mem_support {G : FinSimpleGraph} {a b : ℕ} (w : G.adj.Walk a b)
    (_hp : w.IsPath) {x : ℕ} (hx : x ∈ w.support) (hxa : x ≠ a) (hxb : x ≠ b) :
    x ∈ w.support.tail.dropLast := by
  cases w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hxa
  | @cons _ c _ hac rest =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact absurd rfl hxa
    · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hne : rest.support ≠ [] := rest.support_ne_nil
      have hlast : rest.support.getLast hne = b := rest.getLast_support
      have hdecomp : rest.support = rest.support.dropLast ++ [b] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
      have hx' : x ∈ rest.support.dropLast ++ [b] := hdecomp ▸ hx
      rw [List.mem_append, List.mem_singleton] at hx'
      exact hx'.resolve_right hxb

/-- If `w.support.dropLast ⊆ I`, then every edge of `w` has at least one endpoint in `I`. -/
theorem edge_touches_of_dropLast_sub {G : FinSimpleGraph} {I : Finset ℕ} :
    ∀ {a b : ℕ} (w : G.adj.Walk a b), (∀ x ∈ w.support.dropLast, x ∈ I) →
      ∀ u v, s(u, v) ∈ w.edges → u ∈ I ∨ v ∈ I
  | _, _, .nil, _, _, _, he => by simp at he
  | a, _, .cons hab rest, hI, u, v, he => by
    have haI : a ∈ I := by
      apply hI a
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
      exact List.mem_cons_self
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl haI
      · exact Or.inr haI
    · refine edge_touches_of_dropLast_sub rest (fun x hx => ?_) u v he
      apply hI x
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
      exact List.mem_cons_of_mem _ hx

/-- Bridging two distinct ports `u, v ∈ S` inside a normalized flap `F` via a simple path whose
internal vertices all lie in `I = F.verts \ S` and whose edges all touch `I`. -/
theorem walk_bridge_via_I {F : FinSimpleGraph} {S : Finset ℕ}
    (hI_ne : (F.verts \ S).Nonempty)
    (hcond6 : ∀ x ∈ F.verts \ S, ∀ s ∈ S,
      ∃ p : F.adj.Walk x s, ∀ y ∈ p.support.dropLast, y ∈ F.verts \ S)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (_huv : u ≠ v) :
    ∃ m : F.adj.Walk u v,
      m.IsPath ∧
      (∀ y ∈ m.support.tail.dropLast, y ∈ F.verts \ S) ∧
      (∀ a b, s(a, b) ∈ m.edges → a ∈ F.verts \ S ∨ b ∈ F.verts \ S) := by
  let I := F.verts \ S
  rcases hI_ne with ⟨x₀, hx₀⟩
  obtain ⟨w₁, hw₁⟩ := hcond6 x₀ hx₀ u hu
  obtain ⟨w₂, hw₂⟩ := hcond6 x₀ hx₀ v hv
  let w : F.adj.Walk u v := w₁.reverse.append w₂
  have hw_edges : ∀ a b, s(a, b) ∈ w.edges → a ∈ I ∨ b ∈ I := by
    intro a b he
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse,
        List.mem_reverse] at he
    rcases he with he | he
    · exact edge_touches_of_dropLast_sub w₁ hw₁ a b he
    · exact edge_touches_of_dropLast_sub w₂ hw₂ a b he
  have hw_verts : ∀ y ∈ w.support, y ∈ I ∨ y = u ∨ y = v := by
    intro y hy
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy with hy1 | hy2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy1
      by_cases hyu : y = u
      · exact Or.inr (Or.inl hyu)
      · have hdecomp : w₁.support = w₁.support.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast w₁.support_ne_nil, w₁.getLast_support]
        have hy' : y ∈ w₁.support.dropLast ++ [u] := hdecomp ▸ hy1
        rw [List.mem_append, List.mem_singleton] at hy'
        exact Or.inl (hw₁ y (hy'.resolve_right hyu))
    · by_cases hyv : y = v
      · exact Or.inr (Or.inr hyv)
      · have hdecomp : w₂.support = w₂.support.dropLast ++ [v] := by
          conv_lhs => rw [← List.dropLast_append_getLast w₂.support_ne_nil, w₂.getLast_support]
        have hy' : y ∈ w₂.support.dropLast ++ [v] := hdecomp ▸ hy2
        rw [List.mem_append, List.mem_singleton] at hy'
        exact Or.inl (hw₂ y (hy'.resolve_right hyv))
  let m : F.adj.Walk u v := w.toPath.1
  have hm_path : m.IsPath := w.toPath.2
  refine ⟨m, hm_path, ?_, ?_⟩
  · intro y hy
    have hy_supp : y ∈ m.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hy)
    obtain ⟨hy_ne_u, hy_ne_v⟩ := walk_mem_intern_ne_ends m hm_path hy
    rcases hw_verts y (SimpleGraph.Walk.support_toPath_subset_support w hy_supp) with hyI | hyu | hyv
    · exact hyI
    · exact absurd hyu hy_ne_u
    · exact absurd hyv hy_ne_v
  · intro a b he
    exact hw_edges a b (SimpleGraph.Walk.edges_toPath_subset_edges w he)

private theorem card_le_three_no_two_disj_pairs {S : Finset ℕ} (hS : S.card ≤ 3)
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : u₁ ∈ S) (hv₁ : v₁ ∈ S) (h1 : u₁ ≠ v₁)
    (hu₂ : u₂ ∈ S) (hv₂ : v₂ ∈ S) (h2 : u₂ ≠ v₂)
    (hd11 : u₁ ≠ u₂) (hd12 : u₁ ≠ v₂) (hd21 : v₁ ≠ u₂) (hd22 : v₁ ≠ v₂) : False := by
  have hsub : ({u₁, v₁} ∪ {u₂, v₂} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hdisj : Disjoint ({u₁, v₁} : Finset ℕ) {u₂, v₂} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;>
      first | exact hd11 rfl | exact hd12 rfl | exact hd21 rfl | exact hd22 rfl
  have hc1 : ({u₁, v₁} : Finset ℕ).card = 2 := Finset.card_pair h1
  have hc2 : ({u₂, v₂} : Finset ℕ).card = 2 := Finset.card_pair h2
  have hcu := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

/-- Helper: decomposing a path `w` at its first vertex `u ∈ S` and last vertex `v ∈ S` (when `u ≠ v`)
into a prefix `p : Walk a u` avoiding `S` in `dropLast`, and a suffix `q : Walk v b` avoiding `S`
in `tail`, with `p.support` and `q.support` disjoint and all edges in `w.edges`. -/
private theorem path_split_first_last {G : FinSimpleGraph} (S : Finset ℕ)
    {a b : ℕ} (w : G.adj.Walk a b) (_hp : w.IsPath)
    (hmem : ∃ x ∈ w.support, x ∈ S) :
    ∃ (u v : ℕ) (_hu : u ∈ S) (_hv : v ∈ S)
      (p : G.adj.Walk a u) (mid : G.adj.Walk u v) (q : G.adj.Walk v b),
      w = p.append (mid.append q) ∧
      (∀ x ∈ p.support.dropLast, x ∉ S) ∧
      (∀ x ∈ q.support.tail, x ∉ S) := by
  obtain ⟨u, hu, p, r, hw1, hp_noS⟩ := walk_first_mem S w hmem
  have hr_mem : ∃ x ∈ r.support, x ∈ S := ⟨u, r.start_mem_support, hu⟩
  obtain ⟨v, hv, mid, q, hr2, hq_noS⟩ := walk_last_mem S r hr_mem
  exact ⟨u, v, hu, hv, p, mid, q, by rw [hw1, hr2], hp_noS, hq_noS⟩

/-- Transport a `DisPathsSol` across an equality of graphs without losing `toGraph`. -/
private def DisPathsSol.cast {G₁ G₂ : FinSimpleGraph} {T : List (ℕ × ℕ)} (h : G₁ = G₂)
    (P : DisPathsSol G₁ T) : DisPathsSol G₂ T := h ▸ P

private theorem DisPathsSol.cast_toGraph {G₁ G₂ : FinSimpleGraph} {T : List (ℕ × ℕ)} (h : G₁ = G₂)
    (P : DisPathsSol G₁ T) : (P.cast h).toGraph = P.toGraph := by
  subst h; rfl

/-- Disjointness of `p.support` and `q.support` when `p.append (mid.append q)` is a path with
`u ≠ v`. -/
private theorem path_append_three_disj {G : FinSimpleGraph} {a u v b : ℕ}
    (p : G.adj.Walk a u) (mid : G.adj.Walk u v) (q : G.adj.Walk v b)
    (hp : (p.append (mid.append q)).IsPath) (huv : u ≠ v) :
    p.IsPath ∧ q.IsPath ∧ ∀ x ∈ p.support, x ∉ q.support := by
  have hnd := hp.support_nodup
  have hp_path : p.IsPath := hp.of_append_left
  have hmq_path : (mid.append q).IsPath := hp.of_append_right
  have hq_path : q.IsPath := hmq_path.of_append_right
  refine ⟨hp_path, hq_path, fun x hxp hxq => ?_⟩
  rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
  rcases eq_or_ne x u with rfl | hxu
  · -- `x ∈ q.support` contradicts `(mid.append q).IsPath` since `x ≠ v`
    have hnd_mq := hmq_path.support_nodup
    rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd_mq
    have hx_dl : x ∈ mid.support.dropLast := by
      cases hmid : mid with
      | nil => exact absurd rfl huv
      | cons _ rest =>
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
        exact List.mem_cons_self
    exact hnd_mq.2.2 x hx_dl x hxq rfl
  · have hx_dl : x ∈ p.support.dropLast := by
      have hdecomp : p.support = p.support.dropLast ++ [u] := by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support]
      have hx' : x ∈ p.support.dropLast ++ [u] := hdecomp ▸ hxp
      rw [List.mem_append, List.mem_singleton] at hx'
      exact hx'.resolve_right hxu
    have hx_mq : x ∈ (mid.append q).support :=
      (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hxq)
    exact hnd.2.2 x hx_dl x hx_mq rfl

/-! ## Claim 9.1: Flap clique replacement -/

open Classical in
/-- **Claim 9.1 (forward direction)** (`[FLPSZ]`, p. 45): replacing a terminal-free flap `F` (with
`≤ 3` ports `S ⊆ F.verts` separating `I = F.verts \ S` from the rest of `G`) by a clique on `S`
preserves any `Dis-Paths` solution `P`, with `V(P_H) ⊆ V(P)` and every edge of `P_H` outside
`S × S` already an edge of `P`. -/
public theorem claim_9_1_forward {G F : FinSimpleGraph} {S : Finset ℕ} {T : List (ℕ × ℕ)}
    (hS_sub : S ⊆ F.verts) (hS_card : S.card ≤ 3)
    (hsep : ∀ u v, G.adj.Adj u v → u ∈ F.verts \ S → v ∈ F.verts)
    (hnoTerm : ∀ t ∈ terminals T, t ∉ F.verts)
    (P : DisPathsSol G T) :
    ∃ P_H : DisPathsSol ((G.deleteVerts (F.verts \ S)).addClique S) T,
      P_H.toGraph.verts ⊆ P.toGraph.verts ∧
      (∀ u w, P_H.toGraph.adj.Adj u w → ¬ (u ∈ S ∧ w ∈ S) → P.toGraph.adj.Adj u w) := by
  let I := F.verts \ S
  let H := (G.deleteVerts I).addClique S
  have hsep' : ∀ x y, G.adj.Adj x y → x ∉ I → y ∈ I → x ∈ S := by
    intro x y hxy hx hy
    have hxF : x ∈ F.verts := hsep y x hxy.symm hy
    by_contra hxS
    exact hx (Finset.mem_sdiff.mpr ⟨hxF, hxS⟩)
  -- For any path `P.path i` hitting `I`, it must hit `S` at two distinct internal vertices.
  have hhit_split : ∀ (i : Fin T.length), (∃ x ∈ (P.path i).support, x ∈ I) →
      ∃ (u v : ℕ) (_hu : u ∈ S) (_hv : v ∈ S) (_huv : u ≠ v)
        (_huI : u ∈ (P.path i).support.tail.dropLast)
        (_hvI : v ∈ (P.path i).support.tail.dropLast)
        (w' : H.adj.Walk T[i].1 T[i].2),
        w'.IsPath ∧
        (∀ x ∈ w'.support, x ∈ (P.path i).support) ∧
        (∀ a b, s(a, b) ∈ w'.edges → s(a, b) ∈ (P.path i).edges ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
    intro i ⟨xI, hxI_supp, hxI⟩
    have ha_notF : T[i].1 ∉ F.verts := hnoTerm _ (mem_terminals_fst i)
    have hb_notF : T[i].2 ∉ F.verts := hnoTerm _ (mem_terminals_snd i)
    have ha_notI : T[i].1 ∉ I := fun h => ha_notF (Finset.mem_sdiff.mp h).1
    have hb_notI : T[i].2 ∉ I := fun h => hb_notF (Finset.mem_sdiff.mp h).1
    have hhitS : ∃ x ∈ (P.path i).support, x ∈ S := by
      by_contra hnoS
      have hnoS' : ∀ x ∈ (P.path i).support.dropLast, x ∉ S := fun x hx hxS =>
        hnoS ⟨x, List.mem_of_mem_dropLast hx, hxS⟩
      exact walk_no_I_of_no_S hsep' (P.path i) ha_notI hnoS' xI hxI_supp hxI
    obtain ⟨u, v, hu, hv, p, mid, q, hweq, hp_noS, hq_noS⟩ :=
      path_split_first_last S (P.path i) (P.isPath i) hhitS
    have hp_noI : ∀ x ∈ p.support, x ∉ I := walk_no_I_of_no_S hsep' p ha_notI hp_noS
    have hq_noI : ∀ x ∈ q.support, x ∉ I := walk_no_I_of_no_S_tail hsep' q hb_notI hq_noS
    have huv : u ≠ v := by
      intro heq
      subst heq
      have hmid_nil : mid = .nil := by
        have hmq := (hweq ▸ P.isPath i).of_append_right.of_append_left
        cases mid with
        | nil => rfl
        | cons _ rest =>
          have hnd := hmq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact absurd rest.end_mem_support hnd.1
      rw [hweq, hmid_nil, SimpleGraph.Walk.nil_append] at hxI_supp
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hxI_supp with hx | hx
      · exact hp_noI xI hx hxI
      · exact hq_noI xI hx hxI
    obtain ⟨hp_path, hq_path, hpq_disj⟩ := path_append_three_disj p mid q (hweq ▸ P.isPath i) huv
    have hp_edges : ∀ a b, s(a, b) ∈ p.edges → H.adj.Adj a b := by
      intro a b he
      have habG : G.adj.Adj a b := p.adj_of_mem_edges he
      have haI := hp_noI a (p.fst_mem_support_of_mem_edges he)
      have hbI := hp_noI b (p.snd_mem_support_of_mem_edges he)
      exact Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨habG, haI, hbI⟩)
    have hq_edges : ∀ a b, s(a, b) ∈ q.edges → H.adj.Adj a b := by
      intro a b he
      have habG : G.adj.Adj a b := q.adj_of_mem_edges he
      have haI := hq_noI a (q.fst_mem_support_of_mem_edges he)
      have hbI := hq_noI b (q.snd_mem_support_of_mem_edges he)
      exact Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨habG, haI, hbI⟩)
    have hu_in_G : u ∈ (G.deleteVerts I).verts := by
      refine FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨?_, fun h => (Finset.mem_sdiff.mp h).2 hu⟩
      have huP : u ∈ (P.path i).support :=
        hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p.end_mem_support)
      exact P.toGraph_le.1 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr huP⟩))
    have hv_in_G : v ∈ (G.deleteVerts I).verts := by
      refine FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨?_, fun h => (Finset.mem_sdiff.mp h).2 hv⟩
      have hvP : v ∈ (P.path i).support :=
        hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
          (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr q.start_mem_support)))
      exact P.toGraph_le.1 (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hvP⟩))
    have huv_H : H.adj.Adj u v := Or.inr ⟨huv, hu, hv, hu_in_G, hv_in_G⟩
    let pH := walk_lift_pred p hp_edges
    let qH := walk_lift_pred q hq_edges
    let w' : H.adj.Walk T[i].1 T[i].2 := pH.append (.cons huv_H qH)
    have hu_supp : u ∈ (P.path i).support :=
      hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p.end_mem_support)
    have hv_supp : v ∈ (P.path i).support :=
      hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
        (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr q.start_mem_support)))
    have hu_int : u ∈ (P.path i).support.tail.dropLast :=
      mem_intern_of_mem_support (P.path i) (P.isPath i) hu_supp
        (fun h => ha_notF (h ▸ hS_sub hu)) (fun h => hb_notF (h ▸ hS_sub hu))
    have hv_int : v ∈ (P.path i).support.tail.dropLast :=
      mem_intern_of_mem_support (P.path i) (P.isPath i) hv_supp
        (fun h => ha_notF (h ▸ hS_sub hv)) (fun h => hb_notF (h ▸ hS_sub hv))
    refine ⟨u, v, hu, hv, huv, hu_int, hv_int, w', ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
          SimpleGraph.Walk.support_cons, walk_lift_pred_support, walk_lift_pred_support]
      have hdecomp : p.support = p.support.dropLast ++ [u] := by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support]
      have hnd_p := hp_path.support_nodup
      rw [hdecomp, List.nodup_append] at hnd_p
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨hnd_p.1, ⟨fun h => hpq_disj u p.end_mem_support h, hq_path.support_nodup⟩,
        fun x hx y hy hxy => ?_⟩
      subst hxy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hnd_p.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
      · exact hpq_disj x (List.mem_of_mem_dropLast hx) hy
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with hxp | hxq
      · rw [walk_lift_pred_support] at hxp
        exact hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hxp)
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons, walk_lift_pred_support] at hxq
        rcases hxq with rfl | hxq
        · exact hu_supp
        · exact hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
            (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hxq)))
    · intro a b he
      rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_cons,
          List.mem_cons, walk_lift_pred_edges, walk_lift_pred_edges] at he
      rcases he with hep | heuv | heq
      · left; rw [hweq, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl hep
      · rw [Sym2.eq_iff] at heuv; exact Or.inr heuv
      · left
        rw [hweq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
            List.mem_append, List.mem_append]
        exact Or.inr (Or.inr heq)
  -- At most one path hits `I`.
  have huniq : ∀ i j : Fin T.length,
      (∃ x ∈ (P.path i).support, x ∈ I) → (∃ x ∈ (P.path j).support, x ∈ I) → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨u₁, v₁, hu₁, hv₁, h1, hu₁I, hv₁I, _⟩ := hhit_split i hi
    obtain ⟨u₂, v₂, hu₂, hv₂, h2, hu₂I, hv₂I, _⟩ := hhit_split j hj
    exact card_le_three_no_two_disj_pairs hS_card hu₁ hv₁ h1 hu₂ hv₂ h2
      (fun h => P.intern_disjoint i j hij _ hu₁I (h ▸ hu₂I))
      (fun h => P.intern_disjoint i j hij _ hu₁I (h ▸ hv₂I))
      (fun h => P.intern_disjoint i j hij _ hv₁I (h ▸ hu₂I))
      (fun h => P.intern_disjoint i j hij _ hv₁I (h ▸ hv₂I))
  let wHit (i : Fin T.length) (hi : ∃ x ∈ (P.path i).support, x ∈ I) : H.adj.Walk T[i].1 T[i].2 :=
    (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let wNoHit (i : Fin T.length) (hi : ¬ ∃ x ∈ (P.path i).support, x ∈ I) : H.adj.Walk T[i].1 T[i].2 :=
    walk_lift_pred (P.path i) fun a b he =>
      Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr
        ⟨(P.path i).adj_of_mem_edges he,
         fun ha => hi ⟨a, (P.path i).fst_mem_support_of_mem_edges he, ha⟩,
         fun hb => hi ⟨b, (P.path i).snd_mem_support_of_mem_edges he, hb⟩⟩)
  let pathH (i : Fin T.length) : H.adj.Walk T[i].1 T[i].2 :=
    if hi : ∃ x ∈ (P.path i).support, x ∈ I then wHit i hi else wNoHit i hi
  have hpathH_supp : ∀ i x, x ∈ (pathH i).support → x ∈ (P.path i).support := by
    intro i x hx
    by_cases hi : ∃ y ∈ (P.path i).support, y ∈ I
    · have hpeq : pathH i = wHit i hi := by simp [pathH, hi]
      rw [hpeq] at hx
      exact (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1 x hx
    · have hpeq : pathH i = wNoHit i hi := by simp [pathH, hi]
      rw [hpeq] at hx; dsimp only [wNoHit] at hx
      exact (walk_lift_pred_support (H := H) (P.path i) _) ▸ hx
  have hpathH_isPath : ∀ i, (pathH i).IsPath := by
    intro i
    by_cases hi : ∃ y ∈ (P.path i).support, y ∈ I
    · have hpeq : pathH i = wHit i hi := by simp [pathH, hi]
      rw [hpeq]
      exact (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    · have hpeq : pathH i = wNoHit i hi := by simp [pathH, hi]
      rw [hpeq]; exact walk_lift_pred_isPath (P.path i) _ (P.isPath i)
  have hpathH_intern : ∀ i x, x ∈ (pathH i).support.tail.dropLast →
      x ∈ (P.path i).support.tail.dropLast := by
    intro i x hx
    have hx_supp := hpathH_supp i x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))
    obtain ⟨hxa, hxb⟩ := walk_mem_intern_ne_ends (pathH i) (hpathH_isPath i) hx
    exact mem_intern_of_mem_support (P.path i) (P.isPath i) hx_supp hxa hxb
  have hpathH_edge : ∀ i a b, s(a, b) ∈ (pathH i).edges →
      s(a, b) ∈ (P.path i).edges ∨
      ((∃ x ∈ (P.path i).support, x ∈ I) ∧ a ∈ S ∧ b ∈ S ∧
        a ∈ (P.path i).support.tail.dropLast ∧ b ∈ (P.path i).support.tail.dropLast) := by
    intro i a b he
    by_cases hi : ∃ x ∈ (P.path i).support, x ∈ I
    · have hpeq : pathH i = wHit i hi := by simp [pathH, hi]
      rw [hpeq] at he
      have hspec := (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      rcases hspec.2.2 a b he with hP | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hP
      · exact Or.inr ⟨hi, (hhit_split i hi).choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
      · exact Or.inr ⟨hi, (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
          (hhit_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
    · have hpeq : pathH i = wNoHit i hi := by simp [pathH, hi]
      rw [hpeq] at he; dsimp only [wNoHit] at he
      exact Or.inl ((walk_lift_pred_edges (H := H) (P.path i) _) ▸ he)
  let P_H : DisPathsSol H T :=
    { path := pathH
      terminals_in := fun t ht => FinSimpleGraph.mem_deleteVerts_verts.mpr
        ⟨P.terminals_in t ht, fun h => hnoTerm t ht (Finset.mem_sdiff.mp h).1⟩
      isPath := hpathH_isPath
      intern_avoid_terminals := fun i v hv =>
        P.intern_avoid_terminals i v (hpathH_intern i v hv)
      intern_disjoint := fun i j hij v hvi hvj =>
        P.intern_disjoint i j hij v (hpathH_intern i v hvi) (hpathH_intern j v hvj)
      edge_disjoint := by
        intro i j hij e hei hej
        induction e using Sym2.ind with
        | _ a b =>
          rcases hpathH_edge i a b hei with hiP | ⟨hiI, haS, _, ha_int, _⟩
          · rcases hpathH_edge j a b hej with hjP | ⟨_, _, _, ha_int, hb_int⟩
            · exact P.edge_disjoint i j hij s(a, b) hiP hjP
            · have ha_supp := (P.path i).fst_mem_support_of_mem_edges hiP
              have ha_notT := P.intern_avoid_terminals j a ha_int
              have ha_int_i := mem_intern_of_mem_support (P.path i) (P.isPath i) ha_supp
                (fun h => ha_notT (h ▸ mem_terminals_fst i))
                (fun h => ha_notT (h ▸ mem_terminals_snd i))
              exact P.intern_disjoint i j hij a ha_int_i ha_int
          · rcases hpathH_edge j a b hej with hjP | ⟨hjI, _⟩
            · have ha_supp := (P.path j).fst_mem_support_of_mem_edges hjP
              have ha_notT := P.intern_avoid_terminals i a ha_int
              have ha_int_j := mem_intern_of_mem_support (P.path j) (P.isPath j) ha_supp
                (fun h => ha_notT (h ▸ mem_terminals_fst j))
                (fun h => ha_notT (h ▸ mem_terminals_snd j))
              exact P.intern_disjoint i j hij a ha_int ha_int_j
            · exact hij (huniq i j hiI hjI) }
  refine ⟨P_H, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with ht | hbi
    · exact Finset.mem_union_left _ ht
    · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hxi⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr (hpathH_supp i x (List.mem_toFinset.mp hxi))⟩)
  · rintro u w ⟨i, hi⟩ hnotS
    rcases hpathH_edge i u w hi with hP | ⟨_, huS, hwS, _⟩
    · exact ⟨i, hP⟩
    · exact absurd ⟨huS, hwS⟩ hnotS

open Classical in
/-- **Claim 9.1 (reverse direction)** (`[FLPSZ]`, p. 45):
any `Dis-Paths` solution `P_H` in `H = (G \ I) + K(S)` lifts back to a `Dis-Paths` solution `P` in
`G` by rerouting the unique path using virtual edges through `I` between its first and last port
in `S`. Every vertex of `P` outside `I` lies in `P_H`, and every edge of `P` outside `F.verts × F.verts`
already lies in `P_H`. -/
public theorem claim_9_1_backward {G F : FinSimpleGraph} {S : Finset ℕ} {T : List (ℕ × ℕ)}
    (hF_sub : F.IsSubgraph G) (hS_sub : S ⊆ F.verts) (hS_card : S.card ≤ 3)
    (hI_ne : (F.verts \ S).Nonempty)
    (hcond6 : ∀ x ∈ F.verts \ S, ∀ s ∈ S,
      ∃ p : F.adj.Walk x s, ∀ y ∈ p.support.dropLast, y ∈ F.verts \ S)
    (hnoTerm : ∀ t ∈ terminals T, t ∉ F.verts)
    (P_H : DisPathsSol ((G.deleteVerts (F.verts \ S)).addClique S) T) :
    ∃ P : DisPathsSol G T,
      (∀ x ∈ P.toGraph.verts, x ∉ F.verts \ S → x ∈ P_H.toGraph.verts) ∧
      (∀ u w, P.toGraph.adj.Adj u w → ¬ (u ∈ F.verts ∧ w ∈ F.verts) → P_H.toGraph.adj.Adj u w) := by
  let I := F.verts \ S
  let H := (G.deleteVerts I).addClique S
  have hH_verts_noI : ∀ x ∈ H.verts, x ∉ I := fun x hx =>
    (FinSimpleGraph.mem_deleteVerts_verts.mp hx).2
  have hP_H_noI : ∀ (i : Fin T.length) x, x ∈ (P_H.path i).support → x ∉ I := fun i x hx =>
    hH_verts_noI x (P_H.toGraph_le.1 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩)))
  -- If a path uses any virtual edge (not in `G`), it hits `S` at two distinct internal vertices.
  have hvirt_split : ∀ (i : Fin T.length),
      (∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) →
      ∃ (u v : ℕ) (_hu : u ∈ S) (_hv : v ∈ S) (_huv : u ≠ v)
        (_huI : u ∈ (P_H.path i).support.tail.dropLast)
        (_hvI : v ∈ (P_H.path i).support.tail.dropLast)
        (w' : G.adj.Walk T[i].1 T[i].2),
        w'.IsPath ∧
        (∀ x ∈ w'.support, x ∈ (P_H.path i).support ∨ x ∈ I) ∧
        (∀ a b, s(a, b) ∈ w'.edges → s(a, b) ∈ (P_H.path i).edges ∨ (a ∈ F.verts ∧ b ∈ F.verts ∧ (a ∈ I ∨ b ∈ I))) := by
    intro i ⟨a₀, b₀, he₀, hnotG₀⟩
    have ha₀b₀_H : H.adj.Adj a₀ b₀ := (P_H.path i).adj_of_mem_edges he₀
    have ha₀b₀_S : a₀ ≠ b₀ ∧ a₀ ∈ S ∧ b₀ ∈ S := by
      rcases ha₀b₀_H with hdel | ⟨hne, haS, hbS, _, _⟩
      · exact absurd (FinSimpleGraph.deleteVerts_adj_iff.mp hdel).1 hnotG₀
      · exact ⟨hne, haS, hbS⟩
    have ha_notF : T[i].1 ∉ F.verts := hnoTerm _ (mem_terminals_fst i)
    have hb_notF : T[i].2 ∉ F.verts := hnoTerm _ (mem_terminals_snd i)
    have hhitS : ∃ x ∈ (P_H.path i).support, x ∈ S :=
      ⟨a₀, (P_H.path i).fst_mem_support_of_mem_edges he₀, ha₀b₀_S.2.1⟩
    obtain ⟨u, v, hu, hv, p, mid, q, hweq, hp_noS, hq_noS⟩ :=
      path_split_first_last S (P_H.path i) (P_H.isPath i) hhitS
    have huv : u ≠ v := by
      intro heq
      subst heq
      have hmid_nil : mid = .nil := by
        have hmq := (hweq ▸ P_H.isPath i).of_append_right.of_append_left
        cases mid with
        | nil => rfl
        | cons _ rest =>
          have hnd := hmq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact absurd rest.end_mem_support hnd.1
      rw [hweq, hmid_nil, SimpleGraph.Walk.nil_append] at he₀
      -- Every edge of `p` or `q` has an endpoint outside `S`, impossible for `s(a₀, b₀)`.
      have hno_SS_p : ∀ {x y : ℕ} (w : H.adj.Walk x y), (∀ z ∈ w.support.dropLast, z ∉ S) →
          ∀ c d, s(c, d) ∈ w.edges → ¬ (c ∈ S ∧ d ∈ S) := by
        intro x y w hw c d he ⟨hcS, hdS⟩
        have h1 := edge_touches_of_dropLast_sub (I := w.support.toFinset.filter (· ∉ S)) w
          (fun z hz => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_dropLast hz), hw z hz⟩) c d he
        rcases h1 with h | h
        · exact (Finset.mem_filter.mp h).2 hcS
        · exact (Finset.mem_filter.mp h).2 hdS
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at he₀
      rcases he₀ with he_p | he_q
      · exact hno_SS_p p hp_noS a₀ b₀ he_p ⟨ha₀b₀_S.2.1, ha₀b₀_S.2.2⟩
      · -- For `q`, every edge has its second vertex in `q.support.tail`, hence not in `S`.
        have hno_SS_q : ∀ {x y : ℕ} (w : H.adj.Walk x y), (∀ z ∈ w.support.tail, z ∉ S) →
            ∀ c d, s(c, d) ∈ w.edges → ¬ (c ∈ S ∧ d ∈ S) := by
          intro x y w hw c d he ⟨hcS, hdS⟩
          induction w with
          | nil => simp at he
          | cons _ rest ih =>
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with heq | he
            · have hstart_noS : _ ∉ S := hw _ (by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact rest.start_mem_support)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hstart_noS hdS
              · exact hstart_noS hcS
            · exact ih (fun z hz => hw z (by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail hz)) he
        exact hno_SS_q q hq_noS a₀ b₀ he_q ⟨ha₀b₀_S.2.1, ha₀b₀_S.2.2⟩
    obtain ⟨hp_path, hq_path, hpq_disj⟩ := path_append_three_disj p mid q (hweq ▸ P_H.isPath i) huv
    -- Every edge of `p` has at least one endpoint outside `S`, hence lies in `G`.
    have hp_G : ∀ a b, s(a, b) ∈ p.edges → G.adj.Adj a b := by
      intro a b he
      rcases p.adj_of_mem_edges he with hdel | ⟨_, haS, hbS, _, _⟩
      · exact (FinSimpleGraph.deleteVerts_adj_iff.mp hdel).1
      · exfalso
        have h1 : a ∉ S ∨ b ∉ S := by
          have := edge_touches_of_dropLast_sub (I := (Finset.filter (· ∉ S) (p.support.toFinset))) p
            (fun z hz => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_dropLast hz), hp_noS z hz⟩) a b he
          rcases this with h | h
          · exact Or.inl (Finset.mem_filter.mp h).2
          · exact Or.inr (Finset.mem_filter.mp h).2
        exact h1.elim (fun h => h haS) (fun h => h hbS)
    -- Every edge of `q` has at least one endpoint outside `S`, hence lies in `G`.
    have hq_G : ∀ a b, s(a, b) ∈ q.edges → G.adj.Adj a b := by
      intro a b he
      rcases q.adj_of_mem_edges he with hdel | ⟨_, haS, hbS, _, _⟩
      · exact (FinSimpleGraph.deleteVerts_adj_iff.mp hdel).1
      · exfalso
        have hno_SS_q : ∀ {x y : ℕ} (w : H.adj.Walk x y), (∀ z ∈ w.support.tail, z ∉ S) →
            ∀ c d, s(c, d) ∈ w.edges → ¬ (c ∈ S ∧ d ∈ S) := by
          intro x y w hw c d he' ⟨hcS, hdS⟩
          induction w with
          | nil => simp at he'
          | cons _ rest ih =>
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
            rcases he' with heq | he'
            · have hstart_noS : _ ∉ S := hw _ (by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact rest.start_mem_support)
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hstart_noS hdS
              · exact hstart_noS hcS
            · exact ih (fun z hz => hw z (by rw [SimpleGraph.Walk.support_cons, List.tail_cons]; exact List.mem_of_mem_tail hz)) he'
        exact hno_SS_q q hq_noS a b he ⟨haS, hbS⟩
    obtain ⟨mF, hmF_path, hmF_int, hmF_edges⟩ := walk_bridge_via_I hI_ne hcond6 hu hv huv
    let pG := walk_lift_pred p hp_G
    let mG := walk_lift_pred mF (fun a b he => hF_sub.2 (mF.adj_of_mem_edges he))
    let qG := walk_lift_pred q hq_G
    let w' : G.adj.Walk T[i].1 T[i].2 := pG.append (mG.append qG)
    have hu_supp : u ∈ (P_H.path i).support :=
      hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl p.end_mem_support)
    have hv_supp : v ∈ (P_H.path i).support :=
      hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
        (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr q.start_mem_support)))
    have hu_int : u ∈ (P_H.path i).support.tail.dropLast :=
      mem_intern_of_mem_support (P_H.path i) (P_H.isPath i) hu_supp
        (fun h => ha_notF (h ▸ hS_sub hu)) (fun h => hb_notF (h ▸ hS_sub hu))
    have hv_int : v ∈ (P_H.path i).support.tail.dropLast :=
      mem_intern_of_mem_support (P_H.path i) (P_H.isPath i) hv_supp
        (fun h => ha_notF (h ▸ hS_sub hv)) (fun h => hb_notF (h ▸ hS_sub hv))
    -- Prove `w'.IsPath`: `pG.support.dropLast`, `mF.support.dropLast`, `qG.support` are pairwise disjoint.
    have hp_noI : ∀ x ∈ p.support, x ∉ I := fun x hx =>
      hP_H_noI i x (hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hx))
    have hq_noI : ∀ x ∈ q.support, x ∉ I := fun x hx =>
      hP_H_noI i x (hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
        (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hx))))
    have hm_dl_sub : ∀ x ∈ mF.support.dropLast, x = u ∨ x ∈ I := by
      intro x hx
      cases hm : mF with
      | nil => exact absurd rfl huv
      | cons _ rest =>
        rw [hm, SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil,
            List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (hmF_int x (by rw [hm, SimpleGraph.Walk.support_cons, List.tail_cons]; exact hx))
    have hw'_path : w'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
          SimpleGraph.Walk.support_append_eq_support_dropLast_append, walk_lift_pred_support,
          walk_lift_pred_support, walk_lift_pred_support]
      have hdecomp_p : p.support = p.support.dropLast ++ [u] := by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support]
      have hnd_p := hp_path.support_nodup
      rw [hdecomp_p, List.nodup_append] at hnd_p
      have hdecomp_m : mF.support = mF.support.dropLast ++ [v] := by
        conv_lhs => rw [← List.dropLast_append_getLast mF.support_ne_nil, mF.getLast_support]
      have hnd_m := hmF_path.support_nodup
      rw [hdecomp_m, List.nodup_append] at hnd_m
      rw [List.nodup_append, List.nodup_append]
      refine ⟨hnd_p.1, ⟨hnd_m.1, hq_path.support_nodup, fun x hx y hy hxy => ?_⟩,
        fun x hx y hy hxy => ?_⟩
      · subst hxy
        rcases hm_dl_sub x hx with rfl | hxI
        · exact hpq_disj x p.end_mem_support hy
        · exact hq_noI x hy hxI
      · subst hxy
        rw [List.mem_append] at hy
        rcases hy with hym | hyq
        · rcases hm_dl_sub x hym with rfl | hxI
          · exact hnd_p.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
          · exact hp_noI x (List.mem_of_mem_dropLast hx) hxI
        · exact hpq_disj x (List.mem_of_mem_dropLast hx) hyq
    refine ⟨u, v, hu, hv, huv, hu_int, hv_int, w', hw'_path, ?_, ?_⟩
    · intro x hx
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx with hxp | hxmq
      · rw [walk_lift_pred_support] at hxp
        exact Or.inl (hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hxp))
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hxmq with hxm | hxq
        · rw [walk_lift_pred_support] at hxm
          by_cases hxu : x = u
          · exact Or.inl (hxu ▸ hu_supp)
          · by_cases hxv : x = v
            · exact Or.inl (hxv ▸ hv_supp)
            · exact Or.inr (hmF_int x (mem_intern_of_mem_support mF hmF_path hxm hxu hxv))
        · rw [walk_lift_pred_support] at hxq
          exact Or.inl (hweq ▸ (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
            (Or.inr ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr hxq))))
    · intro a b he
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
          List.mem_append, List.mem_append, walk_lift_pred_edges, walk_lift_pred_edges,
          walk_lift_pred_edges] at he
      rcases he with hep | hem | heq
      · left; rw [hweq, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl hep
      · right
        have habF := mF.adj_of_mem_edges hem
        exact ⟨(F.adj_verts a b habF).1, (F.adj_verts a b habF).2, hmF_edges a b hem⟩
      · left
        rw [hweq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
            List.mem_append, List.mem_append]
        exact Or.inr (Or.inr heq)
  -- At most one path uses a virtual edge.
  have huniq : ∀ i j : Fin T.length,
      (∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) →
      (∃ a b, s(a, b) ∈ (P_H.path j).edges ∧ ¬ G.adj.Adj a b) → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨u₁, v₁, hu₁, hv₁, h1, hu₁I, hv₁I, _⟩ := hvirt_split i hi
    obtain ⟨u₂, v₂, hu₂, hv₂, h2, hu₂I, hv₂I, _⟩ := hvirt_split j hj
    exact card_le_three_no_two_disj_pairs hS_card hu₁ hv₁ h1 hu₂ hv₂ h2
      (fun h => P_H.intern_disjoint i j hij _ hu₁I (h ▸ hu₂I))
      (fun h => P_H.intern_disjoint i j hij _ hu₁I (h ▸ hv₂I))
      (fun h => P_H.intern_disjoint i j hij _ hv₁I (h ▸ hu₂I))
      (fun h => P_H.intern_disjoint i j hij _ hv₁I (h ▸ hv₂I))
  let wVirt (i : Fin T.length) (hi : ∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) :
      G.adj.Walk T[i].1 T[i].2 :=
    (hvirt_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let wNoVirt (i : Fin T.length) (hi : ¬ ∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) :
      G.adj.Walk T[i].1 T[i].2 :=
    walk_lift_pred (P_H.path i) fun a b he => by
      by_contra hnotG; exact hi ⟨a, b, he, hnotG⟩
  let pathG (i : Fin T.length) : G.adj.Walk T[i].1 T[i].2 :=
    if hi : ∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b then wVirt i hi else wNoVirt i hi
  have hpathG_isPath : ∀ i, (pathG i).IsPath := by
    intro i
    by_cases hi : ∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b
    · have hpeq : pathG i = wVirt i hi := by simp [pathG, hi]
      rw [hpeq]
      exact (hvirt_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    · have hpeq : pathG i = wNoVirt i hi := by simp [pathG, hi]
      rw [hpeq]; exact walk_lift_pred_isPath (P_H.path i) _ (P_H.isPath i)
  have hpathG_supp : ∀ i x, x ∈ (pathG i).support →
      x ∈ (P_H.path i).support ∨ ((∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) ∧ x ∈ I) := by
    intro i x hx
    by_cases hi : ∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b
    · have hpeq : pathG i = wVirt i hi := by simp [pathG, hi]
      rw [hpeq] at hx
      rcases (hvirt_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1 x hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hi, h⟩
    · have hpeq : pathG i = wNoVirt i hi := by simp [pathG, hi]
      rw [hpeq] at hx; dsimp only [wNoVirt] at hx
      rw [walk_lift_pred_support] at hx; exact Or.inl hx
  have hpathG_intern : ∀ i x, x ∈ (pathG i).support.tail.dropLast →
      x ∈ (P_H.path i).support.tail.dropLast ∨
      ((∃ a b, s(a, b) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj a b) ∧ x ∈ I) := by
    intro i x hx
    have hx_supp := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
    rcases hpathG_supp i x hx_supp with hxPH | hxI
    · left
      obtain ⟨hxa, hxb⟩ := walk_mem_intern_ne_ends (pathG i) (hpathG_isPath i) hx
      exact mem_intern_of_mem_support (P_H.path i) (P_H.isPath i) hxPH hxa hxb
    · exact Or.inr hxI
  have hpathG_edge : ∀ i a b, s(a, b) ∈ (pathG i).edges →
      s(a, b) ∈ (P_H.path i).edges ∨
      ((∃ c d, s(c, d) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj c d) ∧
        a ∈ F.verts ∧ b ∈ F.verts ∧ (a ∈ I ∨ b ∈ I)) := by
    intro i a b he
    by_cases hi : ∃ c d, s(c, d) ∈ (P_H.path i).edges ∧ ¬ G.adj.Adj c d
    · have hpeq : pathG i = wVirt i hi := by simp [pathG, hi]
      rw [hpeq] at he
      rcases (hvirt_split i hi).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2 a b he with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hi, h⟩
    · have hpeq : pathG i = wNoVirt i hi := by simp [pathG, hi]
      rw [hpeq] at he; dsimp only [wNoVirt] at he
      rw [walk_lift_pred_edges] at he; exact Or.inl he
  let P : DisPathsSol G T :=
    { path := pathG
      terminals_in := fun t ht => (FinSimpleGraph.mem_deleteVerts_verts.mp (P_H.terminals_in t ht)).1
      isPath := hpathG_isPath
      intern_avoid_terminals := fun i v hv ht => by
        rcases hpathG_intern i v hv with hPH | ⟨_, hvI⟩
        · exact P_H.intern_avoid_terminals i v hPH ht
        · exact hnoTerm v ht (Finset.mem_sdiff.mp hvI).1
      intern_disjoint := fun i j hij v hvi hvj => by
        rcases hpathG_intern i v hvi with hiPH | ⟨hiV, hvI⟩
        · rcases hpathG_intern j v hvj with hjPH | ⟨_, hvI⟩
          · exact P_H.intern_disjoint i j hij v hiPH hjPH
          · exact hP_H_noI i v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hiPH)) hvI
        · rcases hpathG_intern j v hvj with hjPH | ⟨hjV, _⟩
          · exact hP_H_noI j v (List.mem_of_mem_tail (List.mem_of_mem_dropLast hjPH)) hvI
          · exact hij (huniq i j hiV hjV)
      edge_disjoint := by
        intro i j hij e hei hej
        induction e using Sym2.ind with
        | _ a b =>
          rcases hpathG_edge i a b hei with hiPH | ⟨hiV, _, _, hIab⟩
          · rcases hpathG_edge j a b hej with hjPH | ⟨_, _, _, hIab⟩
            · exact P_H.edge_disjoint i j hij s(a, b) hiPH hjPH
            · rcases hIab with haI | hbI
              · exact hP_H_noI i a ((P_H.path i).fst_mem_support_of_mem_edges hiPH) haI
              · exact hP_H_noI i b ((P_H.path i).snd_mem_support_of_mem_edges hiPH) hbI
          · rcases hpathG_edge j a b hej with hjPH | ⟨hjV, _⟩
            · rcases hIab with haI | hbI
              · exact hP_H_noI j a ((P_H.path j).fst_mem_support_of_mem_edges hjPH) haI
              · exact hP_H_noI j b ((P_H.path j).snd_mem_support_of_mem_edges hjPH) hbI
            · exact hij (huniq i j hiV hjV) }
  refine ⟨P, ?_, ?_⟩
  · intro x hx hxI
    rcases Finset.mem_union.mp hx with ht | hbi
    · exact Finset.mem_union_left _ ht
    · rcases Finset.mem_biUnion.mp hbi with ⟨i, _, hxi⟩
      rcases hpathG_supp i x (List.mem_toFinset.mp hxi) with hxPH | ⟨_, hI⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hxPH⟩)
      · exact absurd hI hxI
  · rintro u w ⟨i, hi⟩ hnotF
    rcases hpathG_edge i u w hi with hPH | ⟨_, huF, hwF, _⟩
    · exact ⟨i, hPH⟩
    · exact absurd ⟨huF, hwF⟩ hnotF

/-! ## Plane & `C`-flat helper lemmas for Lemma 9.1 -/

/-- Every vertex on a cycle `D` that bounds the outer face of `Γ` lies on `Γ.outerFace`. -/
public theorem PlaneGraph.onOuterFace_of_boundsOuterFace (Γ : PlaneGraph)
    {D : List (Fin Γ.map.F)} (hbounds : Γ.BoundsOuterFace D) {v : ℕ}
    (hv : Γ.OnCycleVert D v) : Γ.OnOuterFace v := by
  have hM := Γ.map_valid.1.1
  have hsame : ∀ a b : Fin Γ.map.F,
      Γ.map.toMap.SameFaceSide D a b →
      (Γ.map.toMap.SameFace Γ.outerFace a ↔ Γ.map.toMap.SameFace Γ.outerFace b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hr =>
      rcases hr with hf | ⟨rfl, hnotD⟩
      · have hsf : Γ.map.toMap.SameFace x y := Quot.sound hf
        exact ⟨fun hx => hx.trans hsf, fun hy => hy.trans hsf.symm⟩
      · constructor
        · intro hx; exact absurd (hbounds.2 x hx) hnotD
        · intro htx
          rcases hbounds.2 (Γ.map.t2 x) htx with ⟨c, hc, hse⟩
          exact absurd ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 x).symm⟩ hnotD
  rcases hv with ⟨c, hc, hlab⟩
  rcases (Map.cycle_two_sides hM Γ.map_sphere hbounds.1.1).2.2 c hc Γ.outerFace with h1 | h2
  · exact ⟨c, (hsame _ _ h1).mp (Γ.map.toMap.sameFace_refl _), hlab⟩
  · refine ⟨Γ.map.t2 c, (hsame _ _ h2).mp (Γ.map.toMap.sameFace_refl _), ?_⟩
    rw [(Γ.map_valid.1.2.1 c).2]; exact hlab

/-- Distinct ports of any flap `F ∈ D.flaps` are adjacent in `D.plane`. -/
public theorem CFlatDecomp.plane_adj_of_mem_ports {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    {F : FinSimpleGraph} (hF : F ∈ D.flaps) {u v : ℕ}
    (hu : u ∈ D.ports F) (hv : v ∈ D.ports F) (huv : u ≠ v) :
    D.plane.adj.Adj u v := by
  have hcard : (D.ports F).card ≤ 3 := D.flap_attach_card F hF
  have hsub : ({u, v} : Finset ℕ) ⊆ D.ports F := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hge2 : 2 ≤ (D.ports F).card := by
    have := Finset.card_le_card hsub; rwa [Finset.card_pair huv] at this
  by_cases h2 : (D.ports F).card = 2
  · have heq : D.ports F = {u, v} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; omega)).symm
    exact D.flap_attach_two F hF u v heq huv
  · have h3 : (D.ports F).card = 3 := by omega
    have hsdiff_ne : (D.ports F \ {u, v}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub' : D.ports F ⊆ {u, v} := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub'; rw [Finset.card_pair huv] at this; omega
    rcases hsdiff_ne with ⟨w, hw⟩
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hsub3 : ({u, v, w} : Finset ℕ) ⊆ D.ports F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hw.1
    have hcard3 : ({u, v, w} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact Ne.symm hw.2.2
      · simp [huv, Ne.symm hw.2.1]
    have heq : D.ports F = {u, v, w} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    exact (D.plane.hasFiniteTriangleFace_adj
      (D.flap_attach_three F hF u v w heq huv (Ne.symm hw.2.1) (Ne.symm hw.2.2))).1

/-! ## Wrap regions and iterative flap clique-reduction -/

open Classical in
/-- The set `U` of vertices of `D.plane` in the closed inner face of cycle `Cs`. -/
@[expose] public noncomputable def CFlatDecomp.wrapBase {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    (Cs : List (Fin D.plane.map.F)) : Finset ℕ :=
  D.plane.verts.filter fun w => D.plane.InClosedInner Cs w

open Classical in
/-- The extended wrapped region `U_all = U ∪ ⋃_{V(F) ∩ U ≠ ∅} V(F)` (`[FLPSZ]`, Lemma 9.1, p. 45). -/
@[expose] public noncomputable def CFlatDecomp.wrapRegion {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    (Cs : List (Fin D.plane.map.F)) : Finset ℕ :=
  D.wrapBase Cs ∪
    (Finset.univ : Finset (Fin D.flaps.length)).biUnion fun idx =>
      if (D.flaps[idx].verts ∩ D.wrapBase Cs).Nonempty then D.flaps[idx].verts else ∅

/-- Iteratively replacing each flap in `L` by a clique on its ports. -/
private def flapReduce {Bstar : FinSimpleGraph} (G : FinSimpleGraph) (D : CFlatDecomp Bstar) :
    List (Fin D.flaps.length) → FinSimpleGraph
  | [] => G
  | idx :: rest =>
    flapReduce ((G.deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx])) D rest

private theorem flapReduce_verts {Bstar : FinSimpleGraph} (G : FinSimpleGraph)
    (D : CFlatDecomp Bstar) (L : List (Fin D.flaps.length)) (v : ℕ) :
    v ∈ (flapReduce G D L).verts ↔
      v ∈ G.verts ∧ ∀ idx ∈ L, v ∉ D.interior D.flaps[idx] := by
  induction L generalizing G with
  | nil => simp [flapReduce]
  | cons idx rest ih =>
    simp only [flapReduce, ih, FinSimpleGraph.addClique, FinSimpleGraph.mem_deleteVerts_verts,
      List.mem_cons, forall_eq_or_imp]
    tauto

private theorem flapReduce_adj {Bstar : FinSimpleGraph} (G : FinSimpleGraph)
    (D : CFlatDecomp Bstar) (hG0_sub : D.G0.verts ⊆ G.verts)
    (L : List (Fin D.flaps.length)) (u w : ℕ) :
    (flapReduce G D L).adj.Adj u w ↔
      (G.adj.Adj u w ∧ ∀ idx ∈ L, u ∉ D.interior D.flaps[idx] ∧ w ∉ D.interior D.flaps[idx]) ∨
      (u ≠ w ∧ ∃ idx ∈ L, u ∈ D.ports D.flaps[idx] ∧ w ∈ D.ports D.flaps[idx]) := by
  induction L generalizing G with
  | nil => simp [flapReduce]
  | cons idx rest ih =>
    have hG0_next : D.G0.verts ⊆ ((G.deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx])).verts := by
      intro x hx
      exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hG0_sub hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    rw [flapReduce, ih _ hG0_next]
    have hports_noI : ∀ (j : Fin D.flaps.length) x, x ∈ D.ports D.flaps[idx] →
        x ∉ D.interior D.flaps[j] := fun j x hx hI =>
      (Finset.mem_sdiff.mp hI).2 (Finset.mem_inter.mp hx).2
    constructor
    · rintro (⟨h1, hrest⟩ | ⟨hne, j, hj, hu, hw⟩)
      · rcases h1 with hdel | ⟨hne, hu, hw, _, _⟩
        · obtain ⟨hG, huI, hwI⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp hdel
          exact Or.inl ⟨hG, fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj
            · exact ⟨huI, hwI⟩
            · exact hrest j hj⟩
        · exact Or.inr ⟨hne, idx, List.mem_cons_self, hu, hw⟩
      · exact Or.inr ⟨hne, j, List.mem_cons_of_mem _ hj, hu, hw⟩
    · rintro (⟨hG, hall⟩ | ⟨hne, j, hj, hu, hw⟩)
      · left
        refine ⟨Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr
          ⟨hG, (hall idx List.mem_cons_self).1, (hall idx List.mem_cons_self).2⟩),
          fun j hj => hall j (List.mem_cons_of_mem _ hj)⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · left
          refine ⟨Or.inr ⟨hne, hu, hw, hG0_next (Finset.mem_inter.mp hu).2,
            hG0_next (Finset.mem_inter.mp hw).2⟩, fun j _ => ⟨hports_noI j u hu, hports_noI j w hw⟩⟩
        · exact Or.inr ⟨hne, j, hj, hu, hw⟩

private theorem flapReduce_deleteVert_comm {Bstar : FinSimpleGraph} (G : FinSimpleGraph)
    (D : CFlatDecomp Bstar) (_hG0_sub : D.G0.verts ⊆ G.verts)
    {v : ℕ} (_hvG0 : v ∈ D.G0.verts) (L : List (Fin D.flaps.length)) :
    (flapReduce G D L).deleteVert v = flapReduce (G.deleteVert v) D L := by
  ext x y
  · simp only [FinSimpleGraph.mem_deleteVert_verts, flapReduce_verts]; tauto
  · have hstep : ∀ (G₁ : FinSimpleGraph) (idx : Fin D.flaps.length),
        ((G₁.deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx])).deleteVert v =
        ((G₁.deleteVert v).deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx]) := by
      intro G₁ idx
      ext a b
      · simp only [FinSimpleGraph.mem_deleteVert_verts, FinSimpleGraph.addClique,
          FinSimpleGraph.mem_deleteVerts_verts]; tauto
      · simp only [FinSimpleGraph.deleteVert_adj_iff, FinSimpleGraph.addClique,
          FinSimpleGraph.deleteVerts_adj_iff, FinSimpleGraph.mem_deleteVerts_verts,
          FinSimpleGraph.mem_deleteVert_verts]
        tauto
    have hcomm : ∀ (G₁ : FinSimpleGraph) (L' : List (Fin D.flaps.length)),
        (flapReduce G₁ D L').deleteVert v = flapReduce (G₁.deleteVert v) D L' := by
      intro G₁ L'
      induction L' generalizing G₁ with
      | nil => rfl
      | cons idx rest ih =>
        dsimp only [flapReduce]
        rw [ih, hstep]
    rw [hcomm]

open Classical in
private theorem flapReduce_forward {G A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
    (hsep : G.IsSep A' B')
    (hB'_verts : Bstar.verts = B'.verts)
    (hB'_le : B'.adj ≤ Bstar.adj)
    (hsep_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v)
    (L : List (Fin D.flaps.length)) (_hL_nodup : L.Nodup)
    {T : List (ℕ × ℕ)} (hnoTerm : ∀ idx ∈ L, ∀ t ∈ terminals T, t ∉ D.flaps[idx].verts)
    (P : DisPathsSol G T) :
    ∃ P_H : DisPathsSol (flapReduce G D L) T,
      P_H.toGraph.verts ⊆ P.toGraph.verts ∧
      (∀ u w, P_H.toGraph.adj.Adj u w →
        (∀ idx ∈ L, ¬ (u ∈ D.ports D.flaps[idx] ∧ w ∈ D.ports D.flaps[idx])) →
        P.toGraph.adj.Adj u w) := by
  -- Helper: `hsep_F` holds in `G` for any flap `idx`.
  have hsep_base : ∀ (idx : Fin D.flaps.length) u v,
      G.adj.Adj u v → u ∈ D.interior D.flaps[idx] → v ∈ D.flaps[idx].verts := by
    intro idx u v huv huI
    have hu_notG0 : u ∉ D.G0.verts := (Finset.mem_sdiff.mp huI).2
    have hu_inB' : u ∈ B'.verts :=
      hB'_verts ▸ (D.flaps_sub _ (List.getElem_mem idx.2)).1 (Finset.mem_sdiff.mp huI).1
    have hu_notA' : u ∉ A'.verts := fun huA' => by
      have hC := (hsep_C u).mp (Finset.mem_inter.mpr ⟨huA', hu_inB'⟩)
      have huG0 : u ∈ D.G0.verts := by
        rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases hC with ⟨c, _, hl⟩; exact ⟨c, hl⟩
      exact hu_notG0 huG0
    have huv_B' : B'.adj.Adj u v := by
      rcases (hsep.2.2.2.1 u v).mp huv with hA' | hB'
      · exact absurd (A'.adj_verts u v hA').1 hu_notA'
      · exact hB'
    rcases D.edges_cover u v (hB'_le huv_B') with hG0 | ⟨H, hH, hHadj⟩
    · exact absurd (D.G0.adj_verts u v hG0).1 hu_notG0
    · rcases List.mem_iff_getElem.mp hH with ⟨j, hj, rfl⟩
      by_cases hij : idx = ⟨j, hj⟩
      · rw [hij]; exact (D.flaps[j].adj_verts u v hHadj).2
      · exact absurd (D.flaps_inter_G0 idx ⟨j, hj⟩ hij
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huI).1, (D.flaps[j].adj_verts u v hHadj).1⟩))
          hu_notG0
  -- Generalize over any `G₁` preserving `hsep_base` on `L`.
  have hgen : ∀ (L' : List (Fin D.flaps.length)) (G₁ : FinSimpleGraph),
      (∀ idx ∈ L', ∀ u v, G₁.adj.Adj u v → u ∈ D.interior D.flaps[idx] → v ∈ D.flaps[idx].verts) →
      (∀ idx ∈ L', ∀ t ∈ terminals T, t ∉ D.flaps[idx].verts) →
      ∀ P₁ : DisPathsSol G₁ T,
      ∃ P_H : DisPathsSol (flapReduce G₁ D L') T,
        P_H.toGraph.verts ⊆ P₁.toGraph.verts ∧
        (∀ u w, P_H.toGraph.adj.Adj u w →
          (∀ idx ∈ L', ¬ (u ∈ D.ports D.flaps[idx] ∧ w ∈ D.ports D.flaps[idx])) →
          P₁.toGraph.adj.Adj u w) := by
    intro L'
    induction L' with
    | nil => intro G₁ _ _ P₁; exact ⟨P₁, Finset.Subset.refl _, fun _ _ h _ => h⟩
    | cons idx rest ih =>
      intro G₁ hsep₁ hnoT₁ P₁
      have hI_eq : D.flaps[idx].verts \ D.ports D.flaps[idx] = D.interior D.flaps[idx] := by
        ext x; simp [CFlatDecomp.ports, CFlatDecomp.interior]
      obtain ⟨P_next, hV1, hE1⟩ := claim_9_1_forward (F := D.flaps[idx]) (S := D.ports D.flaps[idx])
        Finset.inter_subset_left (D.flap_attach_card _ (List.getElem_mem idx.2))
        (fun u v huv hu => hsep₁ idx List.mem_cons_self u v huv (hI_eq ▸ hu))
        (hnoT₁ idx List.mem_cons_self) P₁
      let G₂ := (G₁.deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx])
      have hG₂_eq : (G₁.deleteVerts (D.flaps[idx].verts \ D.ports D.flaps[idx])).addClique (D.ports D.flaps[idx]) = G₂ := by
        simp only [G₂, hI_eq]
      let P_next' : DisPathsSol G₂ T := P_next.cast hG₂_eq
      have hsep₂ : ∀ j ∈ rest, ∀ u v, G₂.adj.Adj u v →
          u ∈ D.interior D.flaps[j] → v ∈ D.flaps[j].verts := by
        intro j hj u v huv huI
        rcases huv with hdel | ⟨_, huS, _, _, _⟩
        · exact hsep₁ j (List.mem_cons_of_mem _ hj) u v
            (FinSimpleGraph.deleteVerts_adj_iff.mp hdel).1 huI
        · exact absurd (Finset.mem_inter.mp huS).2 (Finset.mem_sdiff.mp huI).2
      obtain ⟨P_H, hV2, hE2⟩ := ih G₂ hsep₂ (fun j hj => hnoT₁ j (List.mem_cons_of_mem _ hj)) P_next'
      have hcast_g : P_next'.toGraph = P_next.toGraph := DisPathsSol.cast_toGraph hG₂_eq P_next
      refine ⟨P_H, fun x hx => hV1 (hcast_g ▸ hV2 hx), fun u w huw hnotS => ?_⟩
      have h1 : P_next.toGraph.adj.Adj u w := by
        have h2 := hE2 u w huw (fun j hj => hnotS j (List.mem_cons_of_mem _ hj))
        rwa [hcast_g] at h2
      exact hE1 u w h1 (hnotS idx List.mem_cons_self)
  exact hgen L G (fun idx _ => hsep_base idx) hnoTerm P

open Classical in
private theorem flapReduce_backward {G A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
    (hsep : G.IsSep A' B')
    (hB'_verts : Bstar.verts = B'.verts)
    (hextra : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
      D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v)
    (hnorm : D.IsNormalized)
    {v : ℕ} (hvG0 : v ∈ D.G0.verts)
    (L : List (Fin D.flaps.length)) (hL_nodup : L.Nodup)
    {T : List (ℕ × ℕ)} (hnoTerm : ∀ idx ∈ L, ∀ t ∈ terminals T, t ∉ D.flaps[idx].verts)
    (P_H : DisPathsSol (flapReduce (G.deleteVert v) D L) T) :
    ∃ P : DisPathsSol (G.deleteVert v) T,
      (∀ x ∈ P.toGraph.verts, (∀ idx ∈ L, x ∉ D.interior D.flaps[idx]) → x ∈ P_H.toGraph.verts) ∧
      (∀ u w, P.toGraph.adj.Adj u w →
        (∀ idx ∈ L, ¬ (u ∈ D.flaps[idx].verts ∧ w ∈ D.flaps[idx].verts)) →
        P_H.toGraph.adj.Adj u w) := by
  have hF_sub_del : ∀ idx : Fin D.flaps.length,
      (D.flaps[idx].deleteVert v).IsSubgraph (G.deleteVert v) := by
    intro idx
    have hF := List.getElem_mem idx.2
    have h1 := D.flaps_sub _ hF
    refine ⟨fun x hx => ?_, fun a b hab => ?_⟩
    · obtain ⟨hxF, hxv⟩ := FinSimpleGraph.mem_deleteVert_verts.mp hx
      exact FinSimpleGraph.mem_deleteVert_verts.mpr ⟨hsep.2.1.1 (hB'_verts ▸ h1.1 hxF), hxv⟩
    · obtain ⟨habF, hav, hbv⟩ := FinSimpleGraph.deleteVert_adj_iff.mp hab
      have hab_B' : B'.adj.Adj a b := by
        by_contra hnot
        have hC := hextra a b (h1.2 habF) hnot
        have hnotC : ∀ x ∈ D.interior D.flaps[idx], ¬ D.plane.OnCycleVert D.outerCycle x := by
          intro x hx hxC
          have hxG0 : x ∈ D.G0.verts := by
            rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; rcases hxC with ⟨c, _, hl⟩; exact ⟨c, hl⟩
          exact (Finset.mem_sdiff.mp hx).2 hxG0
        rcases hnorm.2.1 _ hF a b habF with haI | hbI
        · exact hnotC a haI hC.1
        · exact hnotC b hbI hC.2
      exact FinSimpleGraph.deleteVert_adj_iff.mpr ⟨hsep.2.1.2 hab_B', hav, hbv⟩
  have hgen : ∀ (L' : List (Fin D.flaps.length)) (G₁ : FinSimpleGraph),
      L'.Nodup →
      (∀ idx ∈ L', (D.flaps[idx].deleteVert v).IsSubgraph G₁) →
      (∀ idx ∈ L', ∀ t ∈ terminals T, t ∉ D.flaps[idx].verts) →
      v ∉ G₁.verts →
      ∀ P_H₁ : DisPathsSol (flapReduce G₁ D L') T,
      ∃ P₁ : DisPathsSol G₁ T,
        (∀ x ∈ P₁.toGraph.verts, (∀ idx ∈ L', x ∉ D.interior D.flaps[idx]) → x ∈ P_H₁.toGraph.verts) ∧
        (∀ u w, P₁.toGraph.adj.Adj u w →
          (∀ idx ∈ L', ¬ (u ∈ D.flaps[idx].verts ∧ w ∈ D.flaps[idx].verts)) →
          P_H₁.toGraph.adj.Adj u w) := by
    intro L'
    induction L' with
    | nil => intro G₁ _ _ _ _ P_H₁; exact ⟨P_H₁, fun _ h _ => h, fun _ _ h _ => h⟩
    | cons idx rest ih =>
      intro G₁ hnd hsub₁ hnoT₁ hv_notG₁ P_H₁
      rcases List.nodup_cons.mp hnd with ⟨hidx_not_rest, hrest_nd⟩
      let G₂ := (G₁.deleteVerts (D.interior D.flaps[idx])).addClique (D.ports D.flaps[idx])
      have hsub₂ : ∀ j ∈ rest, (D.flaps[j].deleteVert v).IsSubgraph G₂ := by
        intro j hj
        have hne : j ≠ idx := fun h => hidx_not_rest (h ▸ hj)
        have hsub_j := hsub₁ j (List.mem_cons_of_mem _ hj)
        have hnoI : ∀ x ∈ (D.flaps[j].deleteVert v).verts, x ∉ D.interior D.flaps[idx] := by
          intro x hx hI
          have hxFj := (FinSimpleGraph.mem_deleteVert_verts.mp hx).1
          have hxG0 := D.flaps_inter_G0 j idx hne
            (Finset.mem_inter.mpr ⟨hxFj, (Finset.mem_sdiff.mp hI).1⟩)
          exact (Finset.mem_sdiff.mp hI).2 hxG0
        refine ⟨fun x hx => FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hsub_j.1 hx, hnoI x hx⟩,
          fun a b hab => Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr
            ⟨hsub_j.2 hab, hnoI a ((D.flaps[j].deleteVert v).adj_verts a b hab).1,
             hnoI b ((D.flaps[j].deleteVert v).adj_verts a b hab).2⟩)⟩
      have hv_notG₂ : v ∉ G₂.verts := fun h => hv_notG₁ (FinSimpleGraph.mem_deleteVerts_verts.mp h).1
      obtain ⟨P₂, hV2, hE2⟩ := ih G₂ hrest_nd hsub₂
        (fun j hj => hnoT₁ j (List.mem_cons_of_mem _ hj)) hv_notG₂ P_H₁
      -- Now apply `claim_9_1_backward` to `F' := D.flaps[idx].deleteVert v`, `S' := (D.ports F).erase v`.
      let F' := D.flaps[idx].deleteVert v
      let S' := (D.ports D.flaps[idx]).erase v
      have hF'_I : F'.verts \ S' = D.interior D.flaps[idx] := by
        ext x
        simp only [F', S', Finset.mem_sdiff, FinSimpleGraph.mem_deleteVert_verts, Finset.mem_erase,
          CFlatDecomp.ports, CFlatDecomp.interior, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hxF, hxv⟩, hnot⟩
          exact ⟨hxF, fun hxG0 => hnot ⟨hxv, hxF, hxG0⟩⟩
        · rintro ⟨hxF, hxnotG0⟩
          have hxv : x ≠ v := fun h => hxnotG0 (h ▸ hvG0)
          exact ⟨⟨hxF, hxv⟩, fun h => hxnotG0 h.2.2⟩
      have hG₂_eq : (G₁.deleteVerts (F'.verts \ S')).addClique S' = G₂ := by
        rw [hF'_I]
        ext a b
        · rfl
        · simp only [G₂, S', FinSimpleGraph.addClique, Finset.mem_erase,
            FinSimpleGraph.mem_deleteVerts_verts]
          constructor
          · rintro (h | ⟨hne, ⟨_, ha⟩, ⟨_, hb⟩, haV, hbV⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hne, ha, hb, haV, hbV⟩
          · rintro (h | ⟨hne, ha, hb, haV, hbV⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hne, ⟨fun h => hv_notG₁ (h ▸ haV.1), ha⟩,
                ⟨fun h => hv_notG₁ (h ▸ hbV.1), hb⟩, haV, hbV⟩
      have hS'_sub : S' ⊆ F'.verts := by
        intro x hx
        obtain ⟨hxv, hxP⟩ := Finset.mem_erase.mp hx
        exact FinSimpleGraph.mem_deleteVert_verts.mpr ⟨(Finset.mem_inter.mp hxP).1, hxv⟩
      have hS'_card : S'.card ≤ 3 :=
        (Finset.card_erase_le).trans (D.flap_attach_card _ (List.getElem_mem idx.2))
      have hcond6' : ∀ x ∈ F'.verts \ S', ∀ s ∈ S',
          ∃ p : F'.adj.Walk x s, ∀ y ∈ p.support.dropLast, y ∈ F'.verts \ S' := by
        intro x hx s hs
        obtain ⟨hsv, hsP⟩ := Finset.mem_erase.mp hs
        obtain ⟨p, hp⟩ := hnorm.2.2.1 _ (List.getElem_mem idx.2) x (hF'_I ▸ hx) s hsP
        have hp_no_v : ∀ y ∈ p.support, y ≠ v := by
          intro y hy hyv
          subst hyv
          have hdecomp : p.support = p.support.dropLast ++ [s] := by
            conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support]
          have hy' : y ∈ p.support.dropLast ++ [s] := hdecomp ▸ hy
          rw [List.mem_append, List.mem_singleton] at hy'
          rcases hy' with hdl | rfl
          · exact (Finset.mem_sdiff.mp (hp y hdl)).2 hvG0
          · exact hsv rfl
        let p' := walk_lift_pred p fun a b he =>
          FinSimpleGraph.deleteVert_adj_iff.mpr
            ⟨p.adj_of_mem_edges he, hp_no_v a (p.fst_mem_support_of_mem_edges he),
             hp_no_v b (p.snd_mem_support_of_mem_edges he)⟩
        refine ⟨p', fun y hy => ?_⟩
        rw [walk_lift_pred_support] at hy
        exact hF'_I.symm ▸ hp y hy
      let P₂' : DisPathsSol ((G₁.deleteVerts (F'.verts \ S')).addClique S') T := P₂.cast hG₂_eq.symm
      have hP₂'_g : P₂'.toGraph = P₂.toGraph := DisPathsSol.cast_toGraph hG₂_eq.symm P₂
      obtain ⟨P₁, hV1, hE1⟩ := claim_9_1_backward (hsub₁ idx List.mem_cons_self) hS'_sub hS'_card
        (hF'_I.symm ▸ hnorm.1 _ (List.getElem_mem idx.2)) hcond6'
        (fun t ht htF' => hnoT₁ idx List.mem_cons_self t ht (FinSimpleGraph.mem_deleteVert_verts.mp htF').1)
        P₂'
      refine ⟨P₁, fun x hx hnoI => ?_, fun u w huw hnoF => ?_⟩
      · have hxP₂ : x ∈ P₂.toGraph.verts := by
          have := hV1 x hx (hF'_I.symm ▸ hnoI idx List.mem_cons_self)
          rwa [hP₂'_g] at this
        exact hV2 x hxP₂ (fun j hj => hnoI j (List.mem_cons_of_mem _ hj))
      · have hnotF' : ¬ (u ∈ F'.verts ∧ w ∈ F'.verts) := fun ⟨hu, hw⟩ =>
          hnoF idx List.mem_cons_self
            ⟨(FinSimpleGraph.mem_deleteVert_verts.mp hu).1,
             (FinSimpleGraph.mem_deleteVert_verts.mp hw).1⟩
        have hP₂_adj : P₂.toGraph.adj.Adj u w := by
          have := hE1 u w huw hnotF'
          rwa [hP₂'_g] at this
        exact hE2 u w hP₂_adj (fun j hj => hnoF j (List.mem_cons_of_mem _ hj))
  exact hgen L (G.deleteVert v) hL_nodup (fun idx _ => hF_sub_del idx) hnoTerm
    (by simp [FinSimpleGraph.mem_deleteVert_verts]) P_H

/-! ## Lemma 9.1: Irrelevant vertex inside a flat wall -/

open Classical in
/-- **Lemma 9.1** (`[FLPSZ]`, p. 45), proved from `corollary_9_1` and Claim 9.1 with `k ≥ T.length`
and `s = h (2 * k) + 1` concentric cycles, preserving all vertices and edges outside
`D.wrapRegion (C s)`. -/
public theorem lemma_9_1 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    {G A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
    (hsep : G.IsSep A' B')
    (hB'_verts : Bstar.verts = B'.verts)
    (hB'_le : B'.adj ≤ Bstar.adj)
    (hextra : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
      D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v)
    (hsep_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v)
    (hnorm : D.IsNormalized)
    {T : List (ℕ × ℕ)} {k : ℕ} (hk : T.length ≤ k)
    {C : Fin (h (2 * k) + 2) → List (Fin D.plane.map.F)}
    (hconc : D.plane.IsConcentric (h (2 * k) + 1) C)
    (hnoTerm : ∀ t ∈ terminals T, t ∉ D.wrapRegion (C ⟨h (2 * k) + 1, by omega⟩))
    {v : ℕ} (hv : D.plane.InClosedInner (C ⟨0, by omega⟩) v)
    (P : DisPathsSol G T) :
    let U_all := D.wrapRegion (C ⟨h (2 * k) + 1, by omega⟩)
    ∃ P' : DisPathsSol (G.deleteVert v) T,
      (∀ x ∈ P'.toGraph.verts, x ∉ U_all → x ∈ P.toGraph.verts) ∧
      (∀ u w, P'.toGraph.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → P.toGraph.adj.Adj u w) := by
  intro U_all
  let s := h (2 * k) + 1
  let Cs := C ⟨s, by omega⟩
  have hCs : D.plane.IsRealCycle Cs := hconc.1 ⟨s, by omega⟩
  have hh_pos : 1 ≤ h (2 * k) := hProp92.1 (2 * k)
  let U := D.wrapBase Cs
  have hU_sub : U ⊆ U_all := Finset.subset_union_left
  let L : List (Fin D.flaps.length) :=
    (List.finRange D.flaps.length).filter fun idx => decide ((D.flaps[idx].verts ∩ U).Nonempty)
  have hL_nodup : L.Nodup := (List.nodup_finRange _).filter _
  have hL_iff : ∀ idx : Fin D.flaps.length, idx ∈ L ↔ (D.flaps[idx].verts ∩ U).Nonempty := by
    intro idx; simp [L]
  have hL_sub_Uall : ∀ idx ∈ L, D.flaps[idx].verts ⊆ U_all := by
    intro idx hidx x hx
    dsimp only [U_all, CFlatDecomp.wrapRegion]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, ?_⟩)
    have hne : (D.flaps[idx].verts ∩ D.wrapBase Cs).Nonempty := (hL_iff idx).mp hidx
    change x ∈ if (D.flaps[idx].verts ∩ D.wrapBase Cs).Nonempty then D.flaps[idx].verts else ∅
    simp only [hne, ↓reduceIte]; exact hx
  have hnoTerm_L : ∀ idx ∈ L, ∀ t ∈ terminals T, t ∉ D.flaps[idx].verts :=
    fun idx hidx t ht htF => hnoTerm t ht (hL_sub_Uall idx hidx htF)
  have hG0_sub_G : D.G0.verts ⊆ G.verts := fun x hx =>
    hsep.2.1.1 (hB'_verts ▸ D.G0_sub.1 hx)
  -- Step 1: Forward flap reduction over `L`.
  obtain ⟨P_H, hPH_V, hPH_E⟩ :=
    flapReduce_forward hsep hB'_verts hB'_le hsep_C L hL_nodup hnoTerm_L P
  let H := flapReduce G D L
  -- Step 2: Restrict `D.plane` to `Cs` to obtain `Γ₀` and `Cs'` and all inner cycles `C' 0 .. C' s`.
  obtain ⟨Γ₀, Cs', hΓ₀_verts, hΓ₀_sub, hΓ₀_str_adj, hΓ₀_outer,
    hCs'_real, hCs'_on, hCs'_str, hCs'_cl, hΓ₀_inner_cyc⟩ := D.plane.restrictToCycle hCs
  -- Characterize edges of `H` touching `InStrictInner Cs`: they match `D.plane.adj` (and `Γ₀.adj`).
  have hstr_not_C : ∀ u, D.plane.InStrictInner Cs u → ¬ D.plane.OnCycleVert D.outerCycle u := by
    intro u hu huC
    exact D.plane.not_inStrictInner_of_onOuterFace hCs.1
      (D.plane.onOuterFace_of_boundsOuterFace D.outerCycle_bounds huC) hu
  have hstr_in_U : ∀ u, D.plane.InStrictInner Cs u → u ∈ U := fun u hu =>
    Finset.mem_filter.mpr ⟨(PlaneGraph.mem_verts_iff D.plane u).mpr hu.1, Or.inr hu⟩
  have hH_adj_str : ∀ u w, D.plane.InStrictInner Cs u →
      (H.adj.Adj u w → D.plane.adj.Adj u w) := by
    intro u w hu_str huw
    have hu_in_G0 : u ∈ D.G0.verts := by
      rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; exact hu_str.1
    rw [flapReduce_adj G D hG0_sub_G] at huw
    rcases huw with ⟨huwG, hnoI⟩ | ⟨hne, idx, _, huP, hwP⟩
    · have hu_inB' : u ∈ B'.verts := hB'_verts ▸ D.G0_sub.1 hu_in_G0
      have hu_notA' : u ∉ A'.verts := fun huA' =>
        hstr_not_C u hu_str ((hsep_C u).mp (Finset.mem_inter.mpr ⟨huA', hu_inB'⟩))
      have huwB' : B'.adj.Adj u w := by
        rcases (hsep.2.2.2.1 u w).mp huwG with hA' | hB'
        · exact absurd (A'.adj_verts u w hA').1 hu_notA'
        · exact hB'
      rcases D.edges_cover u w (hB'_le huwB') with hG0 | ⟨F, hF, hFadj⟩
      · exact D.G0_adj_le_plane hG0
      · rcases List.mem_iff_getElem.mp hF with ⟨idx, hidx, rfl⟩
        have hidxL : (⟨idx, hidx⟩ : Fin D.flaps.length) ∈ L :=
          (hL_iff ⟨idx, hidx⟩).mpr ⟨u, Finset.mem_inter.mpr ⟨(D.flaps[idx].adj_verts u w hFadj).1, hstr_in_U u hu_str⟩⟩
        rcases hnorm.2.1 _ hF u w hFadj with huI | hwI
        · exact absurd huI (hnoI ⟨idx, hidx⟩ hidxL).1
        · exact absurd hwI (hnoI ⟨idx, hidx⟩ hidxL).2
    · exact D.plane_adj_of_mem_ports (List.getElem_mem idx.2) huP hwP hne
  have hplane_adj_H_str : ∀ u w, D.plane.InStrictInner Cs u →
      D.plane.adj.Adj u w → H.adj.Adj u w := by
    intro u w hu_str huw
    rw [flapReduce_adj G D hG0_sub_G]
    by_cases hG0 : D.G0.adj.Adj u w
    · have huwBstar := D.G0_sub.2 hG0
      have huwB' : B'.adj.Adj u w := by
        by_contra hnot
        exact hstr_not_C u hu_str (hextra u w huwBstar hnot).1
      left
      refine ⟨hsep.2.1.2 huwB', fun idx _ => ⟨?_, ?_⟩⟩
      · exact fun h => (Finset.mem_sdiff.mp h).2 (D.G0.adj_verts u w hG0).1
      · exact fun h => (Finset.mem_sdiff.mp h).2 (D.G0.adj_verts u w hG0).2
    · obtain ⟨F, hF, huP, hwP⟩ := hnorm.2.2.2 u w huw hG0
      rcases List.mem_iff_getElem.mp hF with ⟨idx, hidx, rfl⟩
      have hidxL : (⟨idx, hidx⟩ : Fin D.flaps.length) ∈ L :=
        (hL_iff ⟨idx, hidx⟩).mpr ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huP).1, hstr_in_U u hu_str⟩⟩
      exact Or.inr ⟨D.plane.adj.ne_of_adj huw, ⟨idx, hidx⟩, hidxL, huP, hwP⟩
  -- Step 3: Build `K_fin := H[¬ InStrictInner Cs]` and `H_ext := Γ₀ ∪ K_fin`, and lift `C` to `Γ₀`.
  let K_fin : FinSimpleGraph := H.induce (H.verts.filter fun w => ¬ D.plane.InStrictInner Cs w)
  let H_ext : FinSimpleGraph := Γ₀.toFinSimpleGraph.union K_fin
  have hH_ext_verts : H_ext.verts = H.verts := by
    ext x
    simp only [H_ext, K_fin, FinSimpleGraph.union, FinSimpleGraph.induce, Finset.mem_union,
      Finset.mem_inter, Finset.mem_filter, PlaneGraph.toFinSimpleGraph, hΓ₀_verts]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · have hxG0 : x ∈ D.G0.verts := by
          rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]
          rcases hx with ⟨c, _, hl⟩ | hx_str
          · exact ⟨c, hl⟩
          · exact hx_str.1
        exact (flapReduce_verts G D L x).mpr ⟨hG0_sub_G hxG0, fun idx _ hI => (Finset.mem_sdiff.mp hI).2 hxG0⟩
      · exact hx
    · intro hx
      by_cases hstr : D.plane.InStrictInner Cs x
      · exact Or.inl (Or.inr hstr)
      · exact Or.inr ⟨hx, hx, hstr⟩
  have hH_le_Hext : H.IsSubgraph H_ext := by
    refine ⟨hH_ext_verts.symm ▸ Finset.Subset.refl _, fun u w huw => ?_⟩
    by_cases hu : D.plane.InStrictInner Cs u
    · exact Or.inl (hΓ₀_str_adj u w (hH_adj_str u w hu huw) (Or.inl hu))
    · by_cases hw : D.plane.InStrictInner Cs w
      · exact Or.inl (hΓ₀_str_adj u w (hH_adj_str w u hw huw.symm).symm (Or.inr hw))
      · exact Or.inr ⟨huw,
          Finset.mem_filter.mpr ⟨(H.adj_verts u w huw).1, hu⟩,
          Finset.mem_filter.mpr ⟨(H.adj_verts u w huw).2, hw⟩⟩
  have hHext_str_in_H : ∀ u w, H_ext.adj.Adj u w →
      (D.plane.InStrictInner Cs u ∨ D.plane.InStrictInner Cs w) → H.adj.Adj u w := by
    intro u w huw hstr
    rcases huw with hΓ₀ | hK
    · rcases hstr with hu | hw
      · exact hplane_adj_H_str u w hu (hΓ₀_sub.2 hΓ₀)
      · exact (hplane_adj_H_str w u hw (hΓ₀_sub.2 hΓ₀).symm).symm
    · rcases hstr with hu | hw
      · exact absurd hu (Finset.mem_filter.mp hK.2.1).2
      · exact absurd hw (Finset.mem_filter.mp hK.2.2).2
  have houter_Γ₀ : ∀ u ∈ Γ₀.verts ∩ K_fin.verts, Γ₀.OnOuterFace u := by
    intro u hu
    obtain ⟨huΓ, huK⟩ := Finset.mem_inter.mp hu
    rw [hΓ₀_outer u]
    exact ((hΓ₀_verts u).mp huΓ).resolve_right (Finset.mem_filter.mp (Finset.mem_inter.mp huK).2).2
  have hC_lift : ∀ i : Fin (s + 1),
      ∃ Ci' : List (Fin Γ₀.map.F),
        Γ₀.IsRealCycle Ci' ∧
        (∀ w, Γ₀.OnCycleVert Ci' w ↔ D.plane.OnCycleVert (C i) w) ∧
        (∀ w, Γ₀.InStrictInner Ci' w ↔ D.plane.InStrictInner (C i) w) ∧
        (∀ w, Γ₀.InClosedInner Ci' w ↔ D.plane.InClosedInner (C i) w) := by
    intro i
    by_cases his : i.1 < s
    · exact hΓ₀_inner_cyc (C i) (hconc.1 i) fun w hw =>
        hconc.inStrictInner_lt his (le_refl s) (Or.inl hw)
    · have hi_lt : i.1 < s + 1 := i.2
      have hi_eq : i = ⟨s, by dsimp only [s]; omega⟩ := Fin.ext (by dsimp only [s] at *; omega)
      rw [hi_eq]
      exact ⟨Cs', hCs'_real, hCs'_on, hCs'_str, hCs'_cl⟩
  let C' : Fin (s + 1) → List (Fin Γ₀.map.F) := fun i => (hC_lift i).choose
  have hC'_spec (i : Fin (s + 1)) := (hC_lift i).choose_spec
  have hconc' : Γ₀.IsConcentric s C' := by
    refine ⟨fun i => (hC'_spec i).1, fun i j hij w ⟨hwi, hwj⟩ => ?_, fun i hi w hw => ?_⟩
    · exact hconc.2.1 i j hij w ⟨(hC'_spec i).2.1 w |>.mp hwi, (hC'_spec j).2.1 w |>.mp hwj⟩
    · exact ((hC'_spec ⟨i + 1, by omega⟩).2.2.1 w).mpr
        (hconc.2.2 i hi w (((hC'_spec ⟨i, by omega⟩).2.1 w).mp hw))
  have hnoTerm' : ∀ t ∈ terminals T, ¬ Γ₀.InClosedInner (C' ⟨s, by omega⟩) t := by
    intro t ht htCl
    have htClD := ((hC'_spec ⟨s, by omega⟩).2.2.2 t).mp htCl
    have htU : t ∈ U := Finset.mem_filter.mpr
      ⟨(PlaneGraph.mem_verts_iff D.plane t).mpr (by
        rcases htClD with ⟨c, _, hl⟩ | hstr
        · exact ⟨c, hl⟩
        · exact hstr.1), htClD⟩
    exact hnoTerm t ht (hU_sub htU)
  have hv' : Γ₀.InClosedInner (C' ⟨0, by omega⟩) v :=
    ((hC'_spec ⟨0, by omega⟩).2.2.2 v).mpr hv
  -- Step 4: Lift `P_H` to `H_ext` and apply `corollary_9_1`.
  let P_ext : DisPathsSol H_ext T :=
    P_H.lift_pred (fun t ht => hH_le_Hext.1 (P_H.terminals_in t ht))
      (fun i a b he => hH_le_Hext.2 ((P_H.path i).adj_of_mem_edges he))
  have hP_ext_toGraph : P_ext.toGraph = P_H.toGraph := P_H.lift_pred_toGraph _ _
  obtain ⟨P'_ext, hP'_ext_K', _⟩ :=
    corollary_9_1 hProp92 (G := H_ext) (K := K_fin) (Γ := Γ₀) rfl houter_Γ₀ hk hconc' hnoTerm' hv' P_ext
  -- Step 5: `P'_ext` actually lies in `H.deleteVert v` (the `K'_ext` preservation kills any fake edges).
  let K'_ext := H_ext.induce (H_ext.verts.filter fun w => ¬ Γ₀.InStrictInner (C' ⟨s, by omega⟩) w)
  have hP'_ext_in_Hdel : ∀ (i : Fin T.length) a b,
      s(a, b) ∈ (P'_ext.path i).edges → (H.deleteVert v).adj.Adj a b := by
    intro i a b he
    obtain ⟨hab_ext, hav, hbv⟩ :=
      FinSimpleGraph.deleteVert_adj_iff.mp ((P'_ext.path i).adj_of_mem_edges he)
    refine FinSimpleGraph.deleteVert_adj_iff.mpr ⟨?_, hav, hbv⟩
    by_cases hstr : D.plane.InStrictInner Cs a ∨ D.plane.InStrictInner Cs b
    · exact hHext_str_in_H a b hab_ext hstr
    · rw [not_or] at hstr
      have hab_K' : K'_ext.adj.Adj a b := by
        refine ⟨hab_ext, Finset.mem_filter.mpr ⟨(H_ext.adj_verts a b hab_ext).1, ?_⟩,
          Finset.mem_filter.mpr ⟨(H_ext.adj_verts a b hab_ext).2, ?_⟩⟩
        · exact fun h => hstr.1 (((hC'_spec ⟨s, by omega⟩).2.2.1 a).mp h)
        · exact fun h => hstr.2 (((hC'_spec ⟨s, by omega⟩).2.2.1 b).mp h)
      have hab_Pext : P_ext.toGraph.adj.Adj a b := hP'_ext_K'.2 ⟨⟨i, he⟩, hab_K'⟩
      rw [hP_ext_toGraph] at hab_Pext
      exact P_H.toGraph_le.2 hab_Pext
  have hvG0 : v ∈ D.G0.verts := by
    rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]
    rcases hv with ⟨c, _, hl⟩ | hstr
    · exact ⟨c, hl⟩
    · exact hstr.1
  let P'_H : DisPathsSol (H.deleteVert v) T :=
    P'_ext.lift_pred
      (fun t ht => by
        obtain ⟨ht_ext, htv⟩ := FinSimpleGraph.mem_deleteVert_verts.mp (P'_ext.terminals_in t ht)
        exact FinSimpleGraph.mem_deleteVert_verts.mpr ⟨hH_ext_verts ▸ ht_ext, htv⟩)
      hP'_ext_in_Hdel
  have hP'_H_toGraph : P'_H.toGraph = P'_ext.toGraph := P'_ext.lift_pred_toGraph _ _
  -- Step 6: Backward flap reduction on `G.deleteVert v`.
  have hcomm := flapReduce_deleteVert_comm G D hG0_sub_G hvG0 L
  let P'_H_cast : DisPathsSol (flapReduce (G.deleteVert v) D L) T := P'_H.cast hcomm
  have hP'_H_cast_g : P'_H_cast.toGraph = P'_H.toGraph := DisPathsSol.cast_toGraph hcomm P'_H
  obtain ⟨P', hP'_V, hP'_E⟩ :=
    flapReduce_backward hsep hB'_verts hextra hnorm hvG0 L hL_nodup hnoTerm_L P'_H_cast
  refine ⟨P', ?_, ?_⟩
  · intro x hx hxNotU
    have hx_noI : ∀ idx ∈ L, x ∉ D.interior D.flaps[idx] := fun idx hidx hxI =>
      hxNotU (hL_sub_Uall idx hidx (Finset.mem_sdiff.mp hxI).1)
    have hx_PH' : x ∈ P'_H.toGraph.verts := by
      have := hP'_V x hx hx_noI
      rwa [hP'_H_cast_g] at this
    rw [hP'_H_toGraph] at hx_PH'
    have hx_notStr : ¬ Γ₀.InStrictInner (C' ⟨s, by omega⟩) x := fun hstr =>
      hxNotU (hU_sub (hstr_in_U x (((hC'_spec ⟨s, by omega⟩).2.2.1 x).mp hstr)))
    have hx_K' : x ∈ K'_ext.verts :=
      Finset.mem_inter.mpr ⟨(P'_ext.toGraph_le.1 hx_PH' |> FinSimpleGraph.mem_deleteVert_verts.mp).1,
        Finset.mem_filter.mpr ⟨(P'_ext.toGraph_le.1 hx_PH' |> FinSimpleGraph.mem_deleteVert_verts.mp).1, hx_notStr⟩⟩
    have hx_Pext := hP'_ext_K'.1 (Finset.mem_inter.mpr ⟨hx_PH', hx_K'⟩)
    rw [hP_ext_toGraph] at hx_Pext
    exact hPH_V hx_Pext
  · intro u w huw hnotBoth
    have hnoF : ∀ idx ∈ L, ¬ (u ∈ D.flaps[idx].verts ∧ w ∈ D.flaps[idx].verts) :=
      fun idx hidx ⟨huF, hwF⟩ => hnotBoth ⟨hL_sub_Uall idx hidx huF, hL_sub_Uall idx hidx hwF⟩
    have huw_PH' : P'_H.toGraph.adj.Adj u w := by
      have := hP'_E u w huw hnoF
      rwa [hP'_H_cast_g] at this
    have huw_H : H.adj.Adj u w :=
      (FinSimpleGraph.deleteVert_adj_iff.mp (P'_H.toGraph_le.2 huw_PH')).1
    have hu_notStr : ¬ D.plane.InStrictInner Cs u := fun hu_str => by
      have huw_pl := hH_adj_str u w hu_str huw_H
      have hw_cl := D.plane.adj_closedInner_of_strictInner hCs.1 hu_str huw_pl
      have hw_U : w ∈ U := Finset.mem_filter.mpr
        ⟨(PlaneGraph.mem_verts_iff D.plane w).mpr (by
          rcases hw_cl with ⟨c, _, hl⟩ | hstr
          · exact ⟨c, hl⟩
          · exact hstr.1), hw_cl⟩
      exact hnotBoth ⟨hU_sub (hstr_in_U u hu_str), hU_sub hw_U⟩
    have hw_notStr : ¬ D.plane.InStrictInner Cs w := fun hw_str => by
      have hwu_pl := hH_adj_str w u hw_str huw_H.symm
      have hu_cl := D.plane.adj_closedInner_of_strictInner hCs.1 hw_str hwu_pl
      have hu_U : u ∈ U := Finset.mem_filter.mpr
        ⟨(PlaneGraph.mem_verts_iff D.plane u).mpr (by
          rcases hu_cl with ⟨c, _, hl⟩ | hstr
          · exact ⟨c, hl⟩
          · exact hstr.1), hu_cl⟩
      exact hnotBoth ⟨hU_sub hu_U, hU_sub (hstr_in_U w hw_str)⟩
    rw [hP'_H_toGraph] at huw_PH'
    have huw_K' : K'_ext.adj.Adj u w := by
      have huw_ext := (FinSimpleGraph.deleteVert_adj_iff.mp (P'_ext.toGraph_le.2 huw_PH')).1
      refine ⟨huw_ext,
        Finset.mem_filter.mpr ⟨(H_ext.adj_verts u w huw_ext).1,
          fun h => hu_notStr (((hC'_spec ⟨s, by omega⟩).2.2.1 u).mp h)⟩,
        Finset.mem_filter.mpr ⟨(H_ext.adj_verts u w huw_ext).2,
          fun h => hw_notStr (((hC'_spec ⟨s, by omega⟩).2.2.1 w).mp h)⟩⟩
    have huw_Pext := hP'_ext_K'.2 ⟨huw_PH', huw_K'⟩
    rw [hP_ext_toGraph] at huw_Pext
    exact hPH_E u w huw_Pext fun idx hidx ⟨huP, hwP⟩ =>
      hnoF idx hidx ⟨(Finset.mem_inter.mp huP).1, (Finset.mem_inter.mp hwP).1⟩

/-! ## Vertex deletion on `PlaneGraph` and `CFlatDecomp` (no map surgery) -/

/-- Unlabeling a set `Z` of vertices in a `PlaneGraph` without modifying the underlying sphere map
(`eulerChar = 2` is unchanged, `outerFace` is unchanged, and all real cycles avoiding `Z` survive
verbatim with identical flag lists). -/
@[expose] public def PlaneGraph.unlabelVerts (Γ : PlaneGraph) (Z : Finset ℕ) : PlaneGraph where
  map :=
    { toMap := Γ.map.toMap
      lab := fun x => match Γ.map.lab x with
        | some v => if v ∈ Z then none else some v
        | none => none
      real := fun x =>
        Γ.map.real x &&
        (match Γ.map.lab x with | some u => decide (u ∉ Z) | none => false) &&
        (match Γ.map.lab (Γ.map.t0 x) with | some v => decide (v ∉ Z) | none => false) }
  outerFace := Γ.outerFace
  map_valid := by
    have hV := Γ.map_valid
    have hM := hV.1.1
    refine ⟨⟨hM, fun x => ⟨?_, ?_⟩, fun x y v hx hy => ?_⟩,
      fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun a b ha hb hpair => ?_⟩
    · dsimp only; rw [(hV.1.2.1 x).1]
    · dsimp only; rw [(hV.1.2.1 x).2]
    · dsimp only at hx hy
      cases hgx : Γ.map.lab x with
      | none => simp [hgx] at hx
      | some ux =>
        cases hgy : Γ.map.lab y with
        | none => simp [hgy] at hy
        | some uy =>
          simp only [hgx, hgy] at hx hy
          by_cases hux : ux ∈ Z
          · simp [hux] at hx
          · by_cases huy : uy ∈ Z
            · simp [huy] at hy
            · simp only [hux, huy, ↓reduceIte, Option.some.injEq] at hx hy
              exact hV.1.2.2 x y v (hgx.trans (congrArg some hx)) (hgy.trans (congrArg some hy))
    · dsimp only
      rw [(hV.2.1 x).1, hM.t0_t0]
      cases Γ.map.real x <;> cases Γ.map.lab x <;> cases Γ.map.lab (Γ.map.t0 x) <;> simp [Bool.and_comm]
    · dsimp only
      have hlab2 : Γ.map.lab (Γ.map.t2 x) = Γ.map.lab x := (hV.1.2.1 x).2
      have ht02 : Γ.map.lab (Γ.map.t0 (Γ.map.t2 x)) = Γ.map.lab (Γ.map.t0 x) := by
        rw [hM.t0_t2]; exact (hV.1.2.1 (Γ.map.t0 x)).2
      rw [(hV.2.1 x).2, hlab2, ht02]
    · dsimp only at hx
      simp only [Bool.and_eq_true] at hx
      obtain ⟨⟨hreal, h1⟩, h2⟩ := hx
      have hbase := hV.2.2.1 x hreal
      cases hgx : Γ.map.lab x with
      | none => simp [hgx] at h1
      | some ux =>
        cases hgt : Γ.map.lab (Γ.map.t0 x) with
        | none => simp [hgt] at h2
        | some ut =>
          simp only [hgx, hgt, decide_eq_true_eq] at h1 h2
          simp only [hgx, hgt, h1, h2, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
            true_and]
          intro heq; cases heq; exact hbase.2.2 (hgx.trans hgt.symm)
    · dsimp only at ha hb hpair
      simp only [Bool.and_eq_true] at ha hb
      obtain ⟨⟨ha_r, ha1⟩, ha2⟩ := ha
      obtain ⟨⟨hb_r, hb1⟩, hb2⟩ := hb
      have hlab_eq : ∀ y,
          (match Γ.map.lab y with | some u => decide (u ∉ Z) | none => false) = true →
          (match Γ.map.lab y with | some v => if v ∈ Z then none else some v | none => none) =
          Γ.map.lab y := by
        intro y hy
        cases hgy : Γ.map.lab y with
        | none => simp [hgy] at hy
        | some u => simp only [hgy, decide_eq_true_eq] at hy; simp [hy]
      exact hV.2.2.2 a b ha_r hb_r (by
        simpa only [hlab_eq a ha1, hlab_eq (Γ.map.t0 a) ha2,
          hlab_eq b hb1, hlab_eq (Γ.map.t0 b) hb2] using hpair)
  map_sphere := Γ.map_sphere

public theorem PlaneGraph.unlabelVerts_lab_eq (Γ : PlaneGraph) (Z : Finset ℕ) (x : Fin Γ.map.F)
    (v : ℕ) : (Γ.unlabelVerts Z).map.lab x = some v ↔ Γ.map.lab x = some v ∧ v ∉ Z := by
  dsimp only [unlabelVerts]
  cases h : Γ.map.lab x with
  | none => simp
  | some u =>
    by_cases hu : u ∈ Z
    · simp only [hu, ↓reduceIte, reduceCtorEq, false_iff, not_and, not_not]
      intro heq; cases heq; exact hu
    · simp only [hu, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨h, h ▸ hu⟩, fun h => h.1⟩

public theorem PlaneGraph.unlabelVerts_verts (Γ : PlaneGraph) (Z : Finset ℕ) :
    (Γ.unlabelVerts Z).verts = Γ.verts \ Z := by
  ext v
  rw [PlaneGraph.mem_verts_iff, Finset.mem_sdiff, PlaneGraph.mem_verts_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hlab, hvZ⟩ := (Γ.unlabelVerts_lab_eq Z x v).mp hx
    exact ⟨⟨x, hlab⟩, hvZ⟩
  · rintro ⟨⟨x, hlab⟩, hvZ⟩
    exact ⟨x, (Γ.unlabelVerts_lab_eq Z x v).mpr ⟨hlab, hvZ⟩⟩

public theorem PlaneGraph.unlabelVerts_adj (Γ : PlaneGraph) (Z : Finset ℕ) (u v : ℕ) :
    (Γ.unlabelVerts Z).adj.Adj u v ↔ Γ.adj.Adj u v ∧ u ∉ Z ∧ v ∉ Z := by
  constructor
  · rintro ⟨x, hreal, hu, hv⟩
    obtain ⟨hu', huZ⟩ := (Γ.unlabelVerts_lab_eq Z x u).mp hu
    obtain ⟨hv', hvZ⟩ := (Γ.unlabelVerts_lab_eq Z (Γ.map.t0 x) v).mp hv
    dsimp only [unlabelVerts] at hreal
    simp only [Bool.and_eq_true] at hreal
    exact ⟨⟨x, hreal.1.1, hu', hv'⟩, huZ, hvZ⟩
  · rintro ⟨⟨x, hreal, hu, hv⟩, huZ, hvZ⟩
    refine ⟨x, ?_, (Γ.unlabelVerts_lab_eq Z x u).mpr ⟨hu, huZ⟩,
      (Γ.unlabelVerts_lab_eq Z (Γ.map.t0 x) v).mpr ⟨hv, hvZ⟩⟩
    dsimp only [unlabelVerts]
    simp [hreal, hu, hv, huZ, hvZ]

public theorem PlaneGraph.unlabelVerts_isRealCycle (Γ : PlaneGraph) (Z : Finset ℕ)
    {C : List (Fin Γ.map.F)} (hC : Γ.IsRealCycle C)
    (hZ : ∀ z ∈ Z, ¬ Γ.OnCycleVert C z) :
    (Γ.unlabelVerts Z).IsRealCycle C := by
  refine ⟨hC.1, fun c hc => ?_⟩
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  have hreal := hC.2 _ (List.getElem_mem hi)
  obtain ⟨u, hlu⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 _ hreal).1
  obtain ⟨v, hlv⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 _ hreal).2.1
  have huZ : u ∉ Z := fun h => hZ u h ⟨C[i], List.getElem_mem hi, hlu⟩
  have hvZ : v ∉ Z := fun h => by
    have hnext := hC.1.2.2.2 ⟨i, hi⟩
    have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hnext
    exact hZ v h ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1.1), List.getElem_mem _,
      hlab_eq.symm.trans hlv⟩
  change (Γ.map.real C[i] &&
    (match Γ.map.lab C[i] with | some u => decide (u ∉ Z) | none => false) &&
    (match Γ.map.lab (Γ.map.t0 C[i]) with | some v => decide (v ∉ Z) | none => false)) = true
  simp only [Bool.and_eq_true]
  refine ⟨⟨hreal, ?_⟩, ?_⟩
  · have h1 : Γ.map.lab C[i] = some u := hlu
    rw [h1]; simp [huZ]
  · have h2 : Γ.map.lab (Γ.map.t0 C[i]) = some v := hlv
    rw [h2]; simp [hvZ]

public theorem PlaneGraph.unlabelVerts_onCycleVert (Γ : PlaneGraph) (Z : Finset ℕ)
    {C : List (Fin Γ.map.F)} (hZ : ∀ z ∈ Z, ¬ Γ.OnCycleVert C z) (v : ℕ) :
    (Γ.unlabelVerts Z).OnCycleVert C v ↔ Γ.OnCycleVert C v := by
  constructor
  · rintro ⟨c, hc, hlab⟩; exact ⟨c, hc, ((Γ.unlabelVerts_lab_eq Z c v).mp hlab).1⟩
  · rintro ⟨c, hc, hlab⟩
    exact ⟨c, hc, (Γ.unlabelVerts_lab_eq Z c v).mpr ⟨hlab, fun hvZ => hZ v hvZ ⟨c, hc, hlab⟩⟩⟩

public theorem PlaneGraph.unlabelVerts_inStrictInner (Γ : PlaneGraph) (Z : Finset ℕ)
    {C : List (Fin Γ.map.F)} (hZ : ∀ z ∈ Z, ¬ Γ.OnCycleVert C z) (v : ℕ) :
    (Γ.unlabelVerts Z).InStrictInner C v ↔ Γ.InStrictInner C v ∧ v ∉ Z := by
  constructor
  · rintro ⟨_, hnotC, x, hlab, hside⟩
    obtain ⟨hlab', hvZ⟩ := (Γ.unlabelVerts_lab_eq Z x v).mp hlab
    exact ⟨⟨⟨x, hlab'⟩, fun h => hnotC ((Γ.unlabelVerts_onCycleVert Z hZ v).mpr h), x, hlab', hside⟩, hvZ⟩
  · rintro ⟨⟨_, hnotC, x, hlab, hside⟩, hvZ⟩
    have hlab' := (Γ.unlabelVerts_lab_eq Z x v).mpr ⟨hlab, hvZ⟩
    exact ⟨⟨x, hlab'⟩, fun h => hnotC ((Γ.unlabelVerts_onCycleVert Z hZ v).mp h), x, hlab', hside⟩

public theorem PlaneGraph.unlabelVerts_inClosedInner (Γ : PlaneGraph) (Z : Finset ℕ)
    {C : List (Fin Γ.map.F)} (hZ : ∀ z ∈ Z, ¬ Γ.OnCycleVert C z) (v : ℕ) :
    (Γ.unlabelVerts Z).InClosedInner C v ↔ Γ.InClosedInner C v ∧ v ∉ Z := by
  simp only [PlaneGraph.InClosedInner, Γ.unlabelVerts_onCycleVert Z hZ,
    Γ.unlabelVerts_inStrictInner Z hZ]
  constructor
  · rintro (hC | ⟨hS, hvZ⟩)
    · exact ⟨Or.inl hC, fun hvZ => hZ v hvZ hC⟩
    · exact ⟨Or.inr hS, hvZ⟩
  · rintro ⟨hC | hS, hvZ⟩
    · exact Or.inl hC
    · exact Or.inr ⟨hS, hvZ⟩

public theorem PlaneGraph.unlabelVerts_isConcentric (Γ : PlaneGraph) (Z : Finset ℕ)
    {s : ℕ} {C : Fin (s + 1) → List (Fin Γ.map.F)} (hconc : Γ.IsConcentric s C)
    (hZ : ∀ i : Fin (s + 1), ∀ z ∈ Z, ¬ Γ.OnCycleVert (C i) z) :
    (Γ.unlabelVerts Z).IsConcentric s C := by
  refine ⟨fun i => Γ.unlabelVerts_isRealCycle Z (hconc.1 i) (hZ i),
    fun i j hij v ⟨hi, hj⟩ => hconc.2.1 i j hij v
      ⟨(Γ.unlabelVerts_onCycleVert Z (hZ i) v).mp hi,
       (Γ.unlabelVerts_onCycleVert Z (hZ j) v).mp hj⟩,
    fun i hi v hv => (Γ.unlabelVerts_inStrictInner Z (hZ ⟨i + 1, by omega⟩) v).mpr
      ⟨hconc.2.2 i hi v ((Γ.unlabelVerts_onCycleVert Z (hZ ⟨i, by omega⟩) v).mp hv),
       fun hvZ => hZ ⟨i, by omega⟩ v hvZ ((Γ.unlabelVerts_onCycleVert Z (hZ ⟨i, by omega⟩) v).mp hv)⟩⟩

public theorem PlaneGraph.unlabelVerts_hasFiniteTriangleFace (Γ : PlaneGraph) (Z : Finset ℕ)
    {u v w : ℕ} (htri : Γ.HasFiniteTriangleFace u v w)
    (huZ : u ∉ Z) (hvZ : v ∉ Z) (hwZ : w ∉ Z) :
    (Γ.unlabelVerts Z).HasFiniteTriangleFace u v w := by
  rcases htri with ⟨f, hf_not, hlen, ⟨x, hfx, pos, hmono, hpos_lt, hpos_lab⟩, hreal⟩
  have hM := Γ.map_valid.1.1
  have hlenx : Γ.map.toMap.faceLength x = 3 := by
    rw [hM.faceLength_eq_of_sameFace hfx, hlen]
  have hp0 : pos ⟨0, by simp⟩ = 0 := by
    have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have := hpos_lt ⟨2, by simp⟩; omega
  have hp1 : pos ⟨1, by simp⟩ = 1 := by
    have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have := hpos_lt ⟨2, by simp⟩; omega
  have hp2 : pos ⟨2, by simp⟩ = 2 := by
    have := hmono (show (⟨0, by simp⟩ : Fin [u, v, w].length) < ⟨1, by simp⟩ from by simp)
    have := hmono (show (⟨1, by simp⟩ : Fin [u, v, w].length) < ⟨2, by simp⟩ from by simp)
    have := hpos_lt ⟨2, by simp⟩; omega
  have hlab_face : ∀ y : Fin Γ.map.F, Γ.map.toMap.SameFace f y →
      ∃ a, Γ.map.lab y = some a ∧ a ∉ Z := by
    intro y hfy
    have hxy : Γ.map.toMap.SameFace x y := hfx.symm.trans hfy
    have hget_lab : ∀ m < 3, ∃ a, Γ.map.lab (Γ.map.toMap.faceStep^[m] x) = some a ∧ a ∉ Z := by
      intro m hm
      have hcase : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hcase with rfl | rfl | rfl
      · have h0 := hpos_lab ⟨0, by simp⟩; rw [hp0] at h0; exact ⟨u, h0, huZ⟩
      · have h1 := hpos_lab ⟨1, by simp⟩; rw [hp1] at h1; exact ⟨v, h1, hvZ⟩
      · have h2 := hpos_lab ⟨2, by simp⟩; rw [hp2] at h2; exact ⟨w, h2, hwZ⟩
    rcases (hM.sameFace_iff_orbits).mp hxy with horb | horb
    · obtain ⟨m, hm, hmeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb
      rw [hlenx] at hm; rw [← hmeq]; exact hget_lab m hm
    · have horb_t1 : Γ.map.toMap.SameFaceOrbit x (Γ.map.t1 y) := by
        obtain ⟨k, rfl⟩ := horb
        have hstep_rev : ∀ n (z : Fin Γ.map.F),
            Γ.map.toMap.faceStep^[n] (Γ.map.t1 (Γ.map.toMap.faceStep^[n] z)) = Γ.map.t1 z := by
          intro n; induction n with
          | zero => intro z; rfl
          | succ n ih =>
            intro z
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
            have h1 : Γ.map.toMap.faceStep (Γ.map.t1 (Γ.map.toMap.faceStep (Γ.map.toMap.faceStep^[n] z))) =
                Γ.map.t1 (Γ.map.toMap.faceStep^[n] z) := by
              change Γ.map.t1 (Γ.map.t0 (Γ.map.t1 (Γ.map.t1 (Γ.map.t0 _)))) = _
              rw [hM.t1_t1, hM.t0_t0]
            rw [h1, ih z]
        have h1 : Γ.map.toMap.SameFaceOrbit (Γ.map.t1 (Γ.map.toMap.faceStep^[k] (Γ.map.t0 x)))
            (Γ.map.toMap.faceStep x) := ⟨k, hstep_rev k (Γ.map.t0 x)⟩
        exact Map.sameFaceOrbit_trans ⟨1, rfl⟩ (hM.sameFaceOrbit_symm h1)
      obtain ⟨m, hm, hmeq⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb_t1
      rw [hlenx] at hm
      have hlabt1 : Γ.map.lab (Γ.map.t1 y) = Γ.map.lab y := (Γ.map_valid.1.2.1 y).1
      rw [← hlabt1, ← hmeq]; exact hget_lab m hm
  refine ⟨f, hf_not, hlen, ⟨x, hfx, pos, hmono, hpos_lt, fun i => ?_⟩, fun y hfy => ?_⟩
  · have hlabi := hpos_lab i
    apply (Γ.unlabelVerts_lab_eq Z _ _).mpr
    refine ⟨hlabi, ?_⟩
    fin_cases i
    · exact huZ
    · exact hvZ
    · exact hwZ
  · obtain ⟨a, hla, haZ⟩ := hlab_face y hfy
    have hft0 : Γ.map.toMap.SameFace f (Γ.map.t0 y) := hfy.trans (Quot.sound (Or.inl rfl))
    obtain ⟨b, hlb, hbZ⟩ := hlab_face (Γ.map.t0 y) hft0
    dsimp only [unlabelVerts]
    simp [hreal y hfy, hla, hlb, haZ, hbZ]

/-- Deleting a vertex set `Z ⊆ V(G₀) \ V(C)` from a normalized `C`-flat decomposition `D`, keeping
the exact same underlying sphere map and outer cycle `D.outerCycle`. -/
@[expose] public def CFlatDecomp.deleteVerts {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    (_hnorm : D.IsNormalized) (Z : Finset ℕ)
    (_hZ_G0 : Z ⊆ D.G0.verts)
    (hZ_notC : ∀ z ∈ Z, ¬ D.plane.OnCycleVert D.outerCycle z) :
    CFlatDecomp (Bstar.deleteVerts Z) where
  G0 := D.G0.deleteVerts Z
  flaps := D.flaps.map (·.deleteVerts Z)
  plane := D.plane.unlabelVerts Z
  outerCycle := D.outerCycle
  G0_sub := ⟨fun v hv => by
      obtain ⟨hvG0, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
      exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨D.G0_sub.1 hvG0, hvZ⟩,
    fun u v huv => by
      obtain ⟨huvG0, huZ, hvZ⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
      exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨D.G0_sub.2 huvG0, huZ, hvZ⟩⟩
  flaps_sub := by
    intro H hH
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    refine ⟨fun v hv => ?_, fun u v huv => ?_⟩
    · obtain ⟨hvF, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
      exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨(D.flaps_sub F hF).1 hvF, hvZ⟩
    · obtain ⟨huvF, huZ, hvZ⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
      exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨(D.flaps_sub F hF).2 huvF, huZ, hvZ⟩
  verts_cover := by
    intro v hv
    obtain ⟨hvB, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
    rcases D.verts_cover v hvB with hvG0 | ⟨F, hF, hvF⟩
    · exact Or.inl (FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hvG0, hvZ⟩)
    · exact Or.inr ⟨F.deleteVerts Z, List.mem_map_of_mem hF,
        FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hvF, hvZ⟩⟩
  edges_cover := by
    intro u v huv
    obtain ⟨huvB, huZ, hvZ⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
    rcases D.edges_cover u v huvB with huvG0 | ⟨F, hF, huvF⟩
    · exact Or.inl (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨huvG0, huZ, hvZ⟩)
    · exact Or.inr ⟨F.deleteVerts Z, List.mem_map_of_mem hF,
        FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨huvF, huZ, hvZ⟩⟩
  G0_flap_edge_disj := by
    intro H hH u v ⟨h1, h2⟩
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    exact D.G0_flap_edge_disj F hF u v
      ⟨(FinSimpleGraph.deleteVerts_adj_iff.mp h1).1, (FinSimpleGraph.deleteVerts_adj_iff.mp h2).1⟩
  flaps_edge_disj := by
    intro i j hij u v ⟨h1, h2⟩
    simp only [Fin.getElem_fin, List.getElem_map] at h1 h2
    have hi : i.1 < D.flaps.length := by simpa using i.2
    have hj : j.1 < D.flaps.length := by simpa using j.2
    exact D.flaps_edge_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) u v
      ⟨(FinSimpleGraph.deleteVerts_adj_iff.mp h1).1, (FinSimpleGraph.deleteVerts_adj_iff.mp h2).1⟩
  outerCycle_in_G0 := by
    intro c hc
    obtain ⟨u, v, hlu, hlv, huvG0⟩ := D.outerCycle_in_G0 c hc
    have huZ : u ∉ Z := fun h => hZ_notC u h ⟨c, hc, hlu⟩
    have hvZ : v ∉ Z := fun h => by
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hnext := D.outerCycle_bounds.1.1.2.2.2 ⟨i, hi⟩
      have hlab_eq := NodeMap.IsValid.lab_eq_of_sameVertex D.plane.map_valid.1 hnext
      exact hZ_notC v h ⟨D.outerCycle[(i + 1) % D.outerCycle.length]'(Nat.mod_lt _ D.outerCycle_bounds.1.1.1),
        List.getElem_mem _, hlab_eq.symm.trans hlv⟩
    exact ⟨u, v, (D.plane.unlabelVerts_lab_eq Z c u).mpr ⟨hlu, huZ⟩,
      (D.plane.unlabelVerts_lab_eq Z (D.plane.map.t0 c) v).mpr ⟨hlv, hvZ⟩,
      FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨huvG0, huZ, hvZ⟩⟩
  G0_verts_eq := by
    rw [D.plane.unlabelVerts_verts Z, ← D.G0_verts_eq]
    ext v; simp [FinSimpleGraph.mem_deleteVerts_verts]
  G0_adj_le_plane := fun u v huv => by
    obtain ⟨huvG0, huZ, hvZ⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
    exact (D.plane.unlabelVerts_adj Z u v).mpr ⟨D.G0_adj_le_plane huvG0, huZ, hvZ⟩
  outerCycle_bounds :=
    ⟨D.plane.unlabelVerts_isRealCycle Z D.outerCycle_bounds.1 hZ_notC, D.outerCycle_bounds.2⟩
  flap_attach_card := by
    intro H hH
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    have hsub : (F.deleteVerts Z).verts ∩ (D.G0.deleteVerts Z).verts ⊆ D.ports F := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr
        ⟨(FinSimpleGraph.mem_deleteVerts_verts.mp h1).1, (FinSimpleGraph.mem_deleteVerts_verts.mp h2).1⟩
    exact (Finset.card_le_card hsub).trans (D.flap_attach_card F hF)
  flap_attach_two := by
    intro H hH u v heq huv
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    have hu : u ∈ (F.deleteVerts Z).verts ∩ (D.G0.deleteVerts Z).verts := by rw [heq]; simp
    have hv : v ∈ (F.deleteVerts Z).verts ∩ (D.G0.deleteVerts Z).verts := by rw [heq]; simp
    obtain ⟨huF, huZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hu).1
    obtain ⟨huG0, _⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hu).2
    obtain ⟨hvF, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hv).1
    obtain ⟨hvG0, _⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hv).2
    exact (D.plane.unlabelVerts_adj Z u v).mpr
      ⟨D.plane_adj_of_mem_ports hF (Finset.mem_inter.mpr ⟨huF, huG0⟩)
        (Finset.mem_inter.mpr ⟨hvF, hvG0⟩) huv, huZ, hvZ⟩
  flap_attach_three := by
    intro H hH u v w heq huv huw hvw
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    have hmem : ∀ a ∈ ({u, v, w} : Finset ℕ), a ∈ D.ports F ∧ a ∉ Z := by
      intro a ha
      have ha' : a ∈ (F.deleteVerts Z).verts ∩ (D.G0.deleteVerts Z).verts := heq.symm ▸ ha
      obtain ⟨haF, haZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp ha').1
      obtain ⟨haG0, _⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp ha').2
      exact ⟨Finset.mem_inter.mpr ⟨haF, haG0⟩, haZ⟩
    have hsub : ({u, v, w} : Finset ℕ) ⊆ D.ports F := fun a ha => (hmem a ha).1
    have hcard3 : ({u, v, w} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]; simp [huv, huw]
    have hcardF : (D.ports F).card ≤ 3 := D.flap_attach_card F hF
    have hports_eq : D.ports F = {u, v, w} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact D.plane.unlabelVerts_hasFiniteTriangleFace Z
      (D.flap_attach_three F hF u v w hports_eq huv huw hvw)
      (hmem u (by simp)).2 (hmem v (by simp)).2 (hmem w (by simp)).2
  flaps_inter_G0 := by
    intro i j hij x hx
    simp only [Fin.getElem_fin, List.getElem_map] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨hx1, hxZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp h1
    obtain ⟨hx2, _⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp h2
    have hi : i.1 < D.flaps.length := by simpa using i.2
    have hj : j.1 < D.flaps.length := by simpa using j.2
    exact FinSimpleGraph.mem_deleteVerts_verts.mpr
      ⟨D.flaps_inter_G0 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (Finset.mem_inter.mpr ⟨hx1, hx2⟩), hxZ⟩

public theorem CFlatDecomp.deleteVerts_isNormalized {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    (hnorm : D.IsNormalized) (Z : Finset ℕ) (hZ_G0 : Z ⊆ D.G0.verts)
    (hZ_notC : ∀ z ∈ Z, ¬ D.plane.OnCycleVert D.outerCycle z) :
    (D.deleteVerts hnorm Z hZ_G0 hZ_notC).IsNormalized := by
  let D' := D.deleteVerts hnorm Z hZ_G0 hZ_notC
  have hint_eq : ∀ F : FinSimpleGraph, D'.interior (F.deleteVerts Z) = D.interior F := by
    intro F; ext x
    simp only [D', CFlatDecomp.deleteVerts, CFlatDecomp.interior, Finset.mem_sdiff,
      FinSimpleGraph.mem_deleteVerts_verts]
    constructor
    · rintro ⟨⟨hxF, hxZ⟩, hnot⟩
      exact ⟨hxF, fun hxG0 => hnot ⟨hxG0, hxZ⟩⟩
    · rintro ⟨hxF, hxnotG0⟩
      exact ⟨⟨hxF, fun hxZ => hxnotG0 (hZ_G0 hxZ)⟩, fun h => hxnotG0 h.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H hH
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    rw [hint_eq]; exact hnorm.1 F hF
  · intro H hH u v huv
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    rw [hint_eq]
    exact hnorm.2.1 F hF u v (FinSimpleGraph.deleteVerts_adj_iff.mp huv).1
  · intro H hH u hu v hv
    rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
    rw [hint_eq] at hu ⊢
    obtain ⟨hvF, hvZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hv).1
    obtain ⟨hvG0, _⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp (Finset.mem_inter.mp hv).2
    obtain ⟨p, hp⟩ := hnorm.2.2.1 F hF u hu v (Finset.mem_inter.mpr ⟨hvF, hvG0⟩)
    have hp_noZ : ∀ y ∈ p.support, y ∉ Z := by
      intro y hy hyZ
      have hdecomp : p.support = p.support.dropLast ++ [v] := by
        conv_lhs => rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support]
      have hy' : y ∈ p.support.dropLast ++ [v] := hdecomp ▸ hy
      rw [List.mem_append, List.mem_singleton] at hy'
      rcases hy' with hdl | rfl
      · exact (Finset.mem_sdiff.mp (hp y hdl)).2 (hZ_G0 hyZ)
      · exact hvZ hyZ
    let p' : (F.deleteVerts Z).adj.Walk u v := walk_lift_pred p fun a b he =>
      FinSimpleGraph.deleteVerts_adj_iff.mpr
        ⟨p.adj_of_mem_edges he, hp_noZ a (p.fst_mem_support_of_mem_edges he),
         hp_noZ b (p.snd_mem_support_of_mem_edges he)⟩
    refine ⟨p', fun y hy => ?_⟩
    rw [walk_lift_pred_support] at hy; exact hp y hy
  · intro u v huv hnotG0
    obtain ⟨huv_pl, huZ, hvZ⟩ := (D.plane.unlabelVerts_adj Z u v).mp huv
    have hnotG0' : ¬ D.G0.adj.Adj u v := fun h =>
      hnotG0 (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨h, huZ, hvZ⟩)
    obtain ⟨F, hF, huP, hwP⟩ := hnorm.2.2.2 u v huv_pl hnotG0'
    refine ⟨F.deleteVerts Z, List.mem_map_of_mem hF, ?_, ?_⟩
    · exact Finset.mem_inter.mpr
        ⟨FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨(Finset.mem_inter.mp huP).1, huZ⟩,
         FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨(Finset.mem_inter.mp huP).2, huZ⟩⟩
    · exact Finset.mem_inter.mpr
        ⟨FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨(Finset.mem_inter.mp hwP).1, hvZ⟩,
         FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨(Finset.mem_inter.mp hwP).2, hvZ⟩⟩

open Classical in
public theorem CFlatDecomp.deleteVerts_wrapRegion_sub {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar)
    (hnorm : D.IsNormalized) (Z : Finset ℕ) (hZ_G0 : Z ⊆ D.G0.verts)
    (hZ_notC : ∀ z ∈ Z, ¬ D.plane.OnCycleVert D.outerCycle z)
    {Cs : List (Fin D.plane.map.F)} (hZ_notCs : ∀ z ∈ Z, ¬ D.plane.OnCycleVert Cs z) :
    (D.deleteVerts hnorm Z hZ_G0 hZ_notC).wrapRegion Cs ⊆ D.wrapRegion Cs := by
  let D' := D.deleteVerts hnorm Z hZ_G0 hZ_notC
  have hbase_sub : D'.wrapBase Cs ⊆ D.wrapBase Cs := by
    intro x hx
    obtain ⟨hxV, hxCl⟩ := Finset.mem_filter.mp hx
    dsimp only [D', CFlatDecomp.deleteVerts] at hxV hxCl
    rw [D.plane.unlabelVerts_verts Z, Finset.mem_sdiff] at hxV
    rw [D.plane.unlabelVerts_inClosedInner Z hZ_notCs] at hxCl
    exact Finset.mem_filter.mpr ⟨hxV.1, hxCl.1⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxB | hxbi
  · exact Finset.mem_union_left _ (hbase_sub hxB)
  · rcases Finset.mem_biUnion.mp hxbi with ⟨idx, _, hxF⟩
    split_ifs at hxF with hne
    · have hidx_lt : idx.1 < D.flaps.length := by simpa [D', CFlatDecomp.deleteVerts] using idx.2
      have hget : D'.flaps[idx] = (D.flaps[idx.1]'hidx_lt).deleteVerts Z := List.getElem_map ..
      have hne' : ((D.flaps[idx.1]'hidx_lt).verts ∩ D.wrapBase Cs).Nonempty := by
        rcases hne with ⟨y, hy⟩
        obtain ⟨hyF', hyB'⟩ := Finset.mem_inter.mp hy
        rw [hget] at hyF'
        exact ⟨y, Finset.mem_inter.mpr ⟨(FinSimpleGraph.mem_deleteVerts_verts.mp hyF').1, hbase_sub hyB'⟩⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨idx.1, hidx_lt⟩, Finset.mem_univ _, ?_⟩)
      change x ∈ if ((D.flaps[idx.1]'hidx_lt).verts ∩ D.wrapBase Cs).Nonempty then
        (D.flaps[idx.1]'hidx_lt).verts else ∅
      simp only [hne', ↓reduceIte]
      rw [hget] at hxF
      exact (FinSimpleGraph.mem_deleteVerts_verts.mp hxF).1
    · simp at hxF

/-! ## Claim 9.2, Definition 9.3, and Lemma 9.2 -/

private theorem deleteVerts_insert (G : FinSimpleGraph) (z : ℕ) (Z : Finset ℕ) :
    (G.deleteVert z).deleteVerts Z = G.deleteVerts (insert z Z) := by
  ext x y
  · simp only [FinSimpleGraph.mem_deleteVerts_verts, FinSimpleGraph.mem_deleteVert_verts,
      Finset.mem_insert, not_or]; tauto
  · simp only [FinSimpleGraph.deleteVerts_adj_iff, FinSimpleGraph.deleteVert_adj_iff,
      Finset.mem_insert, not_or]; tauto

private theorem deleteVerts_union (G : FinSimpleGraph) (Z₁ Z₂ : Finset ℕ) :
    (G.deleteVerts Z₁).deleteVerts Z₂ = G.deleteVerts (Z₁ ∪ Z₂) := by
  ext x y
  · simp only [FinSimpleGraph.mem_deleteVerts_verts, Finset.mem_union, not_or]; tauto
  · simp only [FinSimpleGraph.deleteVerts_adj_iff, Finset.mem_union, not_or]; tauto

private theorem deleteVerts_empty (G : FinSimpleGraph) : G.deleteVerts ∅ = G := by
  ext x y
  · simp [FinSimpleGraph.mem_deleteVerts_verts]
  · simp [FinSimpleGraph.deleteVerts_adj_iff]

private theorem isSep_deleteVerts {G A' B' : FinSimpleGraph} (hsep : G.IsSep A' B')
    (Z : Finset ℕ) : (G.deleteVerts Z).IsSep (A'.deleteVerts Z) (B'.deleteVerts Z) := by
  refine ⟨⟨fun v hv => ?_, fun u v huv => ?_⟩, ⟨fun v hv => ?_, fun u v huv => ?_⟩,
    ?_, fun u v => ?_, fun u v ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨h, hZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
    exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hsep.1.1 h, hZ⟩
  · obtain ⟨h, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
    exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hsep.1.2 h, hu, hv⟩
  · obtain ⟨h, hZ⟩ := FinSimpleGraph.mem_deleteVerts_verts.mp hv
    exact FinSimpleGraph.mem_deleteVerts_verts.mpr ⟨hsep.2.1.1 h, hZ⟩
  · obtain ⟨h, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
    exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hsep.2.1.2 h, hu, hv⟩
  · ext v
    simp only [FinSimpleGraph.mem_deleteVerts_verts, Finset.mem_union, hsep.2.2.1]; tauto
  · simp only [FinSimpleGraph.deleteVerts_adj_iff, hsep.2.2.2.1 u v]; tauto
  · exact hsep.2.2.2.2 u v
      ⟨(FinSimpleGraph.deleteVerts_adj_iff.mp h1).1, (FinSimpleGraph.deleteVerts_adj_iff.mp h2).1⟩

open Classical in
/-- **Claim 9.2** (`[FLPSZ]`, p. 46): deleting any vertex set `Z ⊆ InStrictInner (C 0)` preserves
a `Dis-Paths` solution `P` (with `T.length ≤ k` and `s = h (2 * k) + 1`), keeping all vertices and
edges outside `D.wrapRegion (C s)`. -/
public theorem claim_9_2 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    {T : List (ℕ × ℕ)} {k : ℕ} (hk : T.length ≤ k)
    (Z : Finset ℕ) :
    ∀ {G A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
      (_hsep : G.IsSep A' B')
      (_hB'_verts : Bstar.verts = B'.verts)
      (_hB'_le : B'.adj ≤ Bstar.adj)
      (_hextra : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
        D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v)
      (_hsep_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v)
      (_hnorm : D.IsNormalized)
      {C : Fin (h (2 * k) + 2) → List (Fin D.plane.map.F)}
      (_hconc : D.plane.IsConcentric (h (2 * k) + 1) C)
      (_hnoTerm : ∀ t ∈ terminals T, t ∉ D.wrapRegion (C ⟨h (2 * k) + 1, by omega⟩))
      (_hZ : ∀ z ∈ Z, D.plane.InStrictInner (C ⟨0, by omega⟩) z)
      (P : DisPathsSol G T),
      let U_all := D.wrapRegion (C ⟨h (2 * k) + 1, by omega⟩)
      ∃ P' : DisPathsSol (G.deleteVerts Z) T,
        (∀ x ∈ P'.toGraph.verts, x ∉ U_all → x ∈ P.toGraph.verts) ∧
        (∀ u w, P'.toGraph.adj.Adj u w → ¬ (u ∈ U_all ∧ w ∈ U_all) → P.toGraph.adj.Adj u w) := by
  induction Z using Finset.induction with
  | empty =>
    intro G A' B' Bstar D _ _ _ _ _ _ C _ _ _ P
    let P' : DisPathsSol (G.deleteVerts ∅) T := P.cast (deleteVerts_empty G).symm
    have hP'_g : P'.toGraph = P.toGraph := DisPathsSol.cast_toGraph _ P
    exact ⟨P', fun x hx _ => by rwa [hP'_g] at hx, fun u w huw _ => by rwa [hP'_g] at huw⟩
  | @insert z Z' hz_not ih =>
    intro G A' B' Bstar D hsep hB'_verts hB'_le hextra hsep_C hnorm C hconc hnoTerm hZ P
    let s := h (2 * k) + 1
    have hz_str : D.plane.InStrictInner (C ⟨0, by omega⟩) z := hZ z (Finset.mem_insert_self z Z')
    -- Step 1: Delete `z` using `lemma_9_1`.
    obtain ⟨P₁, hP₁_V, hP₁_E⟩ :=
      lemma_9_1 hProp92 hsep hB'_verts hB'_le hextra hsep_C hnorm hk hconc hnoTerm (Or.inr hz_str) P
    -- Step 2: Build `D₁ := D.deleteVerts {z}` and check hypotheses for `Z'`.
    have hz_G0 : ({z} : Finset ℕ) ⊆ D.G0.verts := by
      intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; exact hz_str.1
    have hz_notC : ∀ x ∈ ({z} : Finset ℕ), ¬ D.plane.OnCycleVert D.outerCycle x := by
      intro x hx hxC; rw [Finset.mem_singleton] at hx; subst hx
      exact D.plane.not_inStrictInner_of_onOuterFace (hconc.1 ⟨0, by omega⟩).1
        (D.plane.onOuterFace_of_boundsOuterFace D.outerCycle_bounds hxC) hz_str
    have hz_notCi : ∀ (i : Fin (s + 1)), ∀ x ∈ ({z} : Finset ℕ), ¬ D.plane.OnCycleVert (C i) x := by
      intro i x hx hxCi; rw [Finset.mem_singleton] at hx; subst hx
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi_eq] at hxCi; exact hz_str.2.1 hxCi
      · have hstr_i := hconc.inStrictInner_lt (i := 0) (j := i.1) (by omega) (by omega) (Or.inr hz_str)
        exact hstr_i.2.1 hxCi
    let D₁ := D.deleteVerts hnorm {z} hz_G0 hz_notC
    have hD₁_norm := D.deleteVerts_isNormalized hnorm {z} hz_G0 hz_notC
    have hsep₁ := isSep_deleteVerts hsep {z}
    have hB'₁_verts : (Bstar.deleteVerts {z}).verts = (B'.deleteVerts {z}).verts := by
      ext x; simp [FinSimpleGraph.mem_deleteVerts_verts, hB'_verts]
    have hB'₁_le : (B'.deleteVerts {z}).adj ≤ (Bstar.deleteVerts {z}).adj := fun u v huv => by
      obtain ⟨h1, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
      exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hB'_le h1, hu, hv⟩
    have hextra₁ : ∀ u v, (Bstar.deleteVerts {z}).adj.Adj u v → ¬ (B'.deleteVerts {z}).adj.Adj u v →
        D₁.plane.OnCycleVert D₁.outerCycle u ∧ D₁.plane.OnCycleVert D₁.outerCycle v := by
      intro u v huv hnot
      obtain ⟨h1, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
      have hnot' : ¬ B'.adj.Adj u v := fun h => hnot (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨h, hu, hv⟩)
      obtain ⟨huC, hvC⟩ := hextra u v h1 hnot'
      exact ⟨(D.plane.unlabelVerts_onCycleVert {z} hz_notC u).mpr huC,
        (D.plane.unlabelVerts_onCycleVert {z} hz_notC v).mpr hvC⟩
    have hsep_C₁ : ∀ v, v ∈ (A'.deleteVerts {z}).verts ∩ (B'.deleteVerts {z}).verts ↔
        D₁.plane.OnCycleVert D₁.outerCycle v := by
      intro v
      dsimp only [D₁, CFlatDecomp.deleteVerts]
      rw [Finset.mem_inter, FinSimpleGraph.mem_deleteVerts_verts, FinSimpleGraph.mem_deleteVerts_verts,
        D.plane.unlabelVerts_onCycleVert {z} hz_notC]
      constructor
      · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩; exact (hsep_C v).mp (Finset.mem_inter.mpr ⟨hA, hB⟩)
      · intro hvC
        obtain ⟨hA, hB⟩ := Finset.mem_inter.mp ((hsep_C v).mpr hvC)
        have hvz : v ∉ ({z} : Finset ℕ) := fun h => hz_notC v h hvC
        exact ⟨⟨hA, hvz⟩, ⟨hB, hvz⟩⟩
    have hconc₁ : D₁.plane.IsConcentric s C := D.plane.unlabelVerts_isConcentric {z} hconc hz_notCi
    have hreg_sub : D₁.wrapRegion (C ⟨s, by omega⟩) ⊆ D.wrapRegion (C ⟨s, by omega⟩) :=
      D.deleteVerts_wrapRegion_sub hnorm {z} hz_G0 hz_notC (hz_notCi ⟨s, by omega⟩)
    have hnoTerm₁ : ∀ t ∈ terminals T, t ∉ D₁.wrapRegion (C ⟨s, by omega⟩) :=
      fun t ht h => hnoTerm t ht (hreg_sub h)
    have hZ' : ∀ y ∈ Z', D₁.plane.InStrictInner (C ⟨0, by omega⟩) y := by
      intro y hy
      refine (D.plane.unlabelVerts_inStrictInner {z} (hz_notCi ⟨0, by omega⟩) y).mpr
        ⟨hZ y (Finset.mem_insert_of_mem hy), ?_⟩
      simp only [Finset.mem_singleton]
      exact fun heq => hz_not (heq ▸ hy)
    -- Step 3: Apply IH to `Z'` on `G.deleteVert z`.
    obtain ⟨P₂, hP₂_V, hP₂_E⟩ :=
      ih hsep₁ hB'₁_verts hB'₁_le hextra₁ hsep_C₁ hD₁_norm hconc₁ hnoTerm₁ hZ' P₁
    have hdel_eq := deleteVerts_insert G z Z'
    let P₂' : DisPathsSol (G.deleteVerts (insert z Z')) T := P₂.cast hdel_eq
    have hP₂'_g : P₂'.toGraph = P₂.toGraph := DisPathsSol.cast_toGraph hdel_eq P₂
    refine ⟨P₂', ?_, ?_⟩
    · intro x hx hxNotU
      rw [hP₂'_g] at hx
      exact hP₁_V x (hP₂_V x hx fun h => hxNotU (hreg_sub h)) hxNotU
    · intro u w huw hnotBoth
      rw [hP₂'_g] at huw
      exact hP₁_E u w (hP₂_E u w huw fun ⟨hu, hw⟩ => hnotBoth ⟨hreg_sub hu, hreg_sub hw⟩) hnotBoth

/-- **Definition 9.3** (`[FLPSZ]`, p. 46): a wrapped sequence of `(Z_i, C^i)` pairs in `D.plane` of
wrap depth `r`, where each `Z_i` lies strictly inside `C^i 0`, and each wrap `C^i` avoids all
previously deleted vertex sets `⋃_{j < i} Z_j`. -/
@[expose] public def IsWrappedSeq {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar) (r : ℕ)
    (seq : List (Finset ℕ × (Fin (r + 1) → List (Fin D.plane.map.F)))) : Prop :=
  ∀ (i : Fin seq.length),
    D.plane.IsConcentric r (seq[i]).2 ∧
    (∀ z ∈ (seq[i]).1, D.plane.InStrictInner ((seq[i]).2 ⟨0, by omega⟩) z) ∧
    (∀ (j : Fin seq.length), j.1 < i.1 → ∀ z ∈ (seq[j]).1, ∀ m : Fin (r + 1),
      ¬ D.plane.OnCycleVert ((seq[i]).2 m) z)

/-- The union `⋃_i Z_i` of all deleted vertex sets in a wrapped sequence. -/
@[expose] public def wrapSeqVerts {Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar} {r : ℕ}
    (seq : List (Finset ℕ × (Fin (r + 1) → List (Fin D.plane.map.F)))) : Finset ℕ :=
  (Finset.univ : Finset (Fin seq.length)).biUnion fun i => (seq[i]).1

open Classical in
/-- The union `⋃_i D.wrapRegion (C^i r)` of all wrapped regions in a wrapped sequence. -/
@[expose] public noncomputable def wrapSeqRegion {Bstar : FinSimpleGraph} (D : CFlatDecomp Bstar) {r : ℕ}
    (seq : List (Finset ℕ × (Fin (r + 1) → List (Fin D.plane.map.F)))) : Finset ℕ :=
  (Finset.univ : Finset (Fin seq.length)).biUnion fun i =>
    D.wrapRegion ((seq[i]).2 ⟨r, by omega⟩)

open Classical in
/-- **Lemma 9.2** (`[FLPSZ]`, p. 46): deleting `Z = wrapSeqVerts seq` across any wrapped sequence
`seq` of depth `h (2 * k) + 1` preserves `Dis-Paths` solvability for any `T` with `T.length ≤ k`
and `terminals T` disjoint from `wrapSeqRegion D seq`, while preserving all vertices and edges
outside `wrapSeqRegion D seq`. -/
public theorem lemma_9_2 {h : ℕ → ℕ} (hProp92 : Proposition92Statement h)
    {T : List (ℕ × ℕ)} {k : ℕ} (hk : T.length ≤ k) :
    ∀ (n : ℕ) {G A' B' Bstar : FinSimpleGraph} {D : CFlatDecomp Bstar}
      (_hsep : G.IsSep A' B')
      (_hB'_verts : Bstar.verts = B'.verts)
      (_hB'_le : B'.adj ≤ Bstar.adj)
      (_hextra : ∀ u v, Bstar.adj.Adj u v → ¬ B'.adj.Adj u v →
        D.plane.OnCycleVert D.outerCycle u ∧ D.plane.OnCycleVert D.outerCycle v)
      (_hsep_C : ∀ v, v ∈ A'.verts ∩ B'.verts ↔ D.plane.OnCycleVert D.outerCycle v)
      (_hnorm : D.IsNormalized)
      (seq : List (Finset ℕ × (Fin (h (2 * k) + 2) → List (Fin D.plane.map.F))))
      (_hlen : seq.length = n)
      (_hwrap : IsWrappedSeq D (h (2 * k) + 1) seq)
      (_hnoTerm : ∀ t ∈ terminals T, t ∉ wrapSeqRegion D seq)
      (P : DisPathsSol G T),
      ∃ P' : DisPathsSol (G.deleteVerts (wrapSeqVerts seq)) T,
        (∀ x ∈ P'.toGraph.verts, x ∉ wrapSeqRegion D seq → x ∈ P.toGraph.verts) ∧
        (∀ u w, P'.toGraph.adj.Adj u w →
          ¬ (u ∈ wrapSeqRegion D seq ∧ w ∈ wrapSeqRegion D seq) → P.toGraph.adj.Adj u w) := by
  intro n
  induction n with
  | zero =>
    intro G A' B' Bstar D _ _ _ _ _ _ seq hlen _ _ P
    have hZ_empty : wrapSeqVerts seq = ∅ := by
      ext x; simp only [wrapSeqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists]
      intro i; exact absurd i.2 (by omega)
    have hdel : G.deleteVerts (wrapSeqVerts seq) = G := by rw [hZ_empty, deleteVerts_empty]
    let P' : DisPathsSol (G.deleteVerts (wrapSeqVerts seq)) T := P.cast hdel.symm
    have hP'_g : P'.toGraph = P.toGraph := DisPathsSol.cast_toGraph hdel.symm P
    exact ⟨P', fun x hx _ => by rwa [hP'_g] at hx, fun u w huw _ => by rwa [hP'_g] at huw⟩
  | succ m ih =>
    intro G A' B' Bstar D hsep hB'_verts hB'_le hextra hsep_C hnorm seq hlen hwrap hnoTerm P
    cases seq with
    | nil => simp at hlen
    | cons hd tl =>
      rcases hd with ⟨Z₀, C₀⟩
      let s := h (2 * k) + 1
      have hhd_spec := hwrap ⟨0, by simp⟩
      have hC₀_conc : D.plane.IsConcentric s C₀ := hhd_spec.1
      have hZ₀_str : ∀ z ∈ Z₀, D.plane.InStrictInner (C₀ ⟨0, by omega⟩) z := hhd_spec.2.1
      have hreg0_sub : D.wrapRegion (C₀ ⟨s, by omega⟩) ⊆ wrapSeqRegion D ((Z₀, C₀) :: tl) :=
        fun x hx => Finset.mem_biUnion.mpr ⟨⟨0, by simp⟩, Finset.mem_univ _, hx⟩
      have hnoTerm₀ : ∀ t ∈ terminals T, t ∉ D.wrapRegion (C₀ ⟨s, by omega⟩) :=
        fun t ht h => hnoTerm t ht (hreg0_sub h)
      -- Step 1: Delete `Z₀` using `claim_9_2`.
      obtain ⟨P₁, hP₁_V, hP₁_E⟩ :=
        claim_9_2 hProp92 hk Z₀ hsep hB'_verts hB'_le hextra hsep_C hnorm hC₀_conc hnoTerm₀ hZ₀_str P
      -- Step 2: Build `D₁ := D.deleteVerts Z₀` and lift `tl`.
      have hZ₀_G0 : Z₀ ⊆ D.G0.verts := fun z hz => by
        rw [D.G0_verts_eq, PlaneGraph.mem_verts_iff]; exact (hZ₀_str z hz).1
      have hZ₀_notC : ∀ z ∈ Z₀, ¬ D.plane.OnCycleVert D.outerCycle z := fun z hz hzC =>
        D.plane.not_inStrictInner_of_onOuterFace (hC₀_conc.1 ⟨0, by omega⟩).1
          (D.plane.onOuterFace_of_boundsOuterFace D.outerCycle_bounds hzC) (hZ₀_str z hz)
      let D₁ := D.deleteVerts hnorm Z₀ hZ₀_G0 hZ₀_notC
      have hD₁_norm := D.deleteVerts_isNormalized hnorm Z₀ hZ₀_G0 hZ₀_notC
      have hsep₁ := isSep_deleteVerts hsep Z₀
      have hB'₁_verts : (Bstar.deleteVerts Z₀).verts = (B'.deleteVerts Z₀).verts := by
        ext x; simp [FinSimpleGraph.mem_deleteVerts_verts, hB'_verts]
      have hB'₁_le : (B'.deleteVerts Z₀).adj ≤ (Bstar.deleteVerts Z₀).adj := fun u v huv => by
        obtain ⟨h1, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
        exact FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hB'_le h1, hu, hv⟩
      have hextra₁ : ∀ u v, (Bstar.deleteVerts Z₀).adj.Adj u v → ¬ (B'.deleteVerts Z₀).adj.Adj u v →
          D₁.plane.OnCycleVert D₁.outerCycle u ∧ D₁.plane.OnCycleVert D₁.outerCycle v := by
        intro u v huv hnot
        obtain ⟨h1, hu, hv⟩ := FinSimpleGraph.deleteVerts_adj_iff.mp huv
        have hnot' : ¬ B'.adj.Adj u v := fun h => hnot (FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨h, hu, hv⟩)
        obtain ⟨huC, hvC⟩ := hextra u v h1 hnot'
        exact ⟨(D.plane.unlabelVerts_onCycleVert Z₀ hZ₀_notC u).mpr huC,
          (D.plane.unlabelVerts_onCycleVert Z₀ hZ₀_notC v).mpr hvC⟩
      have hsep_C₁ : ∀ v, v ∈ (A'.deleteVerts Z₀).verts ∩ (B'.deleteVerts Z₀).verts ↔
          D₁.plane.OnCycleVert D₁.outerCycle v := by
        intro v
        dsimp only [D₁, CFlatDecomp.deleteVerts]
        rw [Finset.mem_inter, FinSimpleGraph.mem_deleteVerts_verts, FinSimpleGraph.mem_deleteVerts_verts,
          D.plane.unlabelVerts_onCycleVert Z₀ hZ₀_notC]
        constructor
        · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩; exact (hsep_C v).mp (Finset.mem_inter.mpr ⟨hA, hB⟩)
        · intro hvC
          obtain ⟨hA, hB⟩ := Finset.mem_inter.mp ((hsep_C v).mpr hvC)
          have hvZ₀ : v ∉ Z₀ := fun h => hZ₀_notC v h hvC
          exact ⟨⟨hA, hvZ₀⟩, ⟨hB, hvZ₀⟩⟩
      -- Note `D₁.plane.map.F = D.plane.map.F` definitionally!
      let tl' : List (Finset ℕ × (Fin (s + 1) → List (Fin D₁.plane.map.F))) :=
        tl.map fun p => (p.1 \ Z₀, p.2)
      have htl'_len : tl'.length = m := by
        simp only [tl', List.length_map]; simp only [List.length_cons] at hlen; omega
      have htl'_wrap : IsWrappedSeq D₁ s tl' := by
        intro i
        have hi_lt : i.1 < tl.length := by simpa [tl'] using i.2
        have hspec := hwrap ⟨i.1 + 1, by simp; omega⟩
        have hZ₀_notCi : ∀ m' : Fin (s + 1), ∀ z ∈ Z₀, ¬ D.plane.OnCycleVert (tl[i.1].2 m') z :=
          fun m' z hz => hspec.2.2 ⟨0, by simp⟩ (Nat.zero_lt_succ _) z hz m'
        have hget : tl'[i] = (tl[i.1].1 \ Z₀, tl[i.1].2) := List.getElem_map ..
        rw [hget]
        refine ⟨D.plane.unlabelVerts_isConcentric Z₀ hspec.1 hZ₀_notCi, ?_, ?_⟩
        · intro z hz
          obtain ⟨hz_in, hz_not0⟩ := Finset.mem_sdiff.mp hz
          exact (D.plane.unlabelVerts_inStrictInner Z₀ (hZ₀_notCi ⟨0, by omega⟩) z).mpr
            ⟨hspec.2.1 z hz_in, hz_not0⟩
        · intro j hj z hz m'
          have hj_lt : j.1 < tl.length := by simpa [tl'] using j.2
          have hgetj : tl'[j] = (tl[j.1].1 \ Z₀, tl[j.1].2) := List.getElem_map ..
          rw [hgetj] at hz
          dsimp only [D₁, CFlatDecomp.deleteVerts]
          rw [D.plane.unlabelVerts_onCycleVert Z₀ (hZ₀_notCi m')]
          exact hspec.2.2 ⟨j.1 + 1, by simp; omega⟩ (by simp; omega) z (Finset.mem_sdiff.mp hz).1 m'
      have hreg_tl_sub : wrapSeqRegion D₁ tl' ⊆ wrapSeqRegion D ((Z₀, C₀) :: tl) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
        have hi_lt : i.1 < tl.length := by simpa [tl'] using i.2
        have hget : tl'[i] = (tl[i.1].1 \ Z₀, tl[i.1].2) := List.getElem_map ..
        rw [hget] at hxi
        have hspec := hwrap ⟨i.1 + 1, by simp; omega⟩
        have hZ₀_notCs : ∀ z ∈ Z₀, ¬ D.plane.OnCycleVert (tl[i.1].2 ⟨s, by omega⟩) z :=
          fun z hz => hspec.2.2 ⟨0, by simp⟩ (Nat.zero_lt_succ _) z hz ⟨s, by omega⟩
        have hxi' := D.deleteVerts_wrapRegion_sub hnorm Z₀ hZ₀_G0 hZ₀_notC hZ₀_notCs hxi
        exact Finset.mem_biUnion.mpr ⟨⟨i.1 + 1, by simp; omega⟩, Finset.mem_univ _, hxi'⟩
      have hnoTerm₁ : ∀ t ∈ terminals T, t ∉ wrapSeqRegion D₁ tl' :=
        fun t ht h => hnoTerm t ht (hreg_tl_sub h)
      -- Step 3: Apply IH on `tl'` and `G.deleteVerts Z₀`.
      obtain ⟨P₂, hP₂_V, hP₂_E⟩ :=
        ih hsep₁ hB'₁_verts hB'₁_le hextra₁ hsep_C₁ hD₁_norm tl' htl'_len htl'_wrap hnoTerm₁ P₁
      have hverts_eq : Z₀ ∪ wrapSeqVerts tl' = wrapSeqVerts ((Z₀, C₀) :: tl) := by
        ext x
        simp only [Finset.mem_union, wrapSeqVerts, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (hx0 | ⟨i, hxi⟩)
          · exact ⟨⟨0, by simp⟩, hx0⟩
          · have hi_lt : i.1 < tl.length := by simpa [tl'] using i.2
            have hget : tl'[i] = (tl[i.1].1 \ Z₀, tl[i.1].2) := List.getElem_map ..
            rw [hget] at hxi
            exact ⟨⟨i.1 + 1, by simp; omega⟩, (Finset.mem_sdiff.mp hxi).1⟩
        · rintro ⟨⟨idx, hidx⟩, hxi⟩
          cases idx with
          | zero => exact Or.inl hxi
          | succ j =>
            by_cases hx0 : x ∈ Z₀
            · exact Or.inl hx0
            · right
              have hj_lt : j < tl'.length := by simp [tl']; simp at hidx; omega
              refine ⟨⟨j, hj_lt⟩, ?_⟩
              have hget : tl'[j]'hj_lt = ((tl[j]'(by simp at hidx; omega)).1 \ Z₀,
                (tl[j]'(by simp at hidx; omega)).2) := List.getElem_map ..
              rw [Fin.getElem_fin, hget]
              exact Finset.mem_sdiff.mpr ⟨hxi, hx0⟩
      have hdel_eq : (G.deleteVerts Z₀).deleteVerts (wrapSeqVerts tl') =
          G.deleteVerts (wrapSeqVerts ((Z₀, C₀) :: tl)) := by
        rw [deleteVerts_union, hverts_eq]
      let P₂' : DisPathsSol (G.deleteVerts (wrapSeqVerts ((Z₀, C₀) :: tl))) T := P₂.cast hdel_eq
      have hP₂'_g : P₂'.toGraph = P₂.toGraph := DisPathsSol.cast_toGraph hdel_eq P₂
      refine ⟨P₂', ?_, ?_⟩
      · intro x hx hxNotU
        rw [hP₂'_g] at hx
        exact hP₁_V x (hP₂_V x hx fun h => hxNotU (hreg_tl_sub h)) fun h => hxNotU (hreg0_sub h)
      · intro u w huw hnotBoth
        rw [hP₂'_g] at huw
        exact hP₁_E u w (hP₂_E u w huw fun ⟨hu, hw⟩ => hnotBoth ⟨hreg_tl_sub hu, hreg_tl_sub hw⟩)
          fun ⟨hu, hw⟩ => hnotBoth ⟨hreg0_sub hu, hreg0_sub hw⟩

end

end MinorDecomp
