module

public import MinorDecomp.Flow.Spec
public import MinorDecomp.Bridge.Menger
public import MinorDecomp.Society.Depth
public import MinorDecomp.Society.Uncrossing
import MinorDecomp.Wram.FastArithHook

/-!
# Minimum-separator and cut-split corollaries of `disjointPaths`

This file bridges `IsDisjointPathsAnswer` (`MinorDecomp/Flow/Spec.lean`) to the graph-theoretic
interfaces used across the rest of the repository:

* `isDisjointPathsAnswer_menger_in`: converts `IsDisjointPathsAnswer` on an induced subgraph `G[V]`
  into `G.HasDisjointPathsIn V X Z k` or `G.IsMinSeparatorIn V X Z S.toFinset` witnessed by
  `G.HasDisjointPathsIn V X Z S.toFinset.card` (`MinorDecomp/Bridge/Menger.lean`), together with
  the reachable side `IsReachableSide`.
* `isDisjointPathsAnswer_minCut_ordered`: specializes to all vertices `V = Finset.range H.n` for
  Lemma 11.1 (`MinorDecomp/Society/OrderedBags.lean`), giving either `H.HasDisjointPaths X Z k`
  (`k ≤ H.minCut X Z`), or a minimum separator `S` with `S.toFinset.card = H.minCut X Z < k`
  (`MinorDecomp/Society/Depth.lean`) and a minimum cut split
  `H.IsCutSplit (Finset.range H.n) X Z A B` (`MinorDecomp/Society/Uncrossing.lean`) with
  `A = A_side.toFinset`, `B = (Finset.range H.n \ A) ∪ S.toFinset`, and `A ∩ B = S.toFinset`.
* `markSet_replicate_one`: the all-ones mark array marks `Finset.range n`.
-/

namespace MinorDecomp.Flow

/-! ## Conversions between statement `Path` and `G.adj.Walk` -/

private lemma getLastD_cons_of_ne_nil {a d₁ d₂ : ℕ} {l : List ℕ} (hl : l ≠ []) :
    (a :: l).getLastD d₁ = l.getLastD d₂ := by
  induction l generalizing a d₁ d₂ with
  | nil => exact absurd rfl hl
  | cons b t ih =>
    cases t with
    | nil => rfl
    | cons c t' =>
      simp only [List.getLastD_cons]

private lemma list_to_walk {G : Graph} :
    ∀ (vs es : List ℕ), vs ≠ [] → vs.Nodup → es.length + 1 = vs.length →
      (∀ i : Fin es.length, ∃ hm : es[i] < G.m,
        Joins (G.edge ⟨es[i], hm⟩) (vs.getD i 0) (vs.getD (i + 1) 0)) →
      ∃ w : G.adj.Walk (vs.headD 0) (vs.getLastD 0), w.IsPath ∧ w.support = vs := by
  intro vs
  induction vs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons a rest ih =>
    intro es _ hnd hlen hedges
    cases rest with
    | nil =>
      refine ⟨.nil, .nil, rfl⟩
    | cons b tail =>
      cases es with
      | nil => simp at hlen
      | cons e es' =>
        have hnd_a : a ∉ b :: tail := (List.nodup_cons.mp hnd).1
        have hnd_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2
        have hne_ab : a ≠ b := fun h => hnd_a (h ▸ List.mem_cons_self ..)
        obtain ⟨hm0, hjoin0⟩ := hedges ⟨0, by simp⟩
        have hab : G.adj.Adj a b :=
          ⟨hne_ab, G.edge ⟨e, hm0⟩, List.getElem_mem hm0, by simpa using hjoin0⟩
        have hedges' : ∀ i : Fin es'.length, ∃ hm : es'[i] < G.m,
            Joins (G.edge ⟨es'[i], hm⟩) ((b :: tail).getD i 0) ((b :: tail).getD (i + 1) 0) := by
          intro ⟨i, hi⟩
          obtain ⟨hm, hj⟩ := hedges ⟨i + 1, by simp [hi]⟩
          exact ⟨hm, by simpa using hj⟩
        obtain ⟨w', hw'_path, hw'_supp⟩ :=
          ih es' (List.cons_ne_nil _ _) hnd_rest (by simp at hlen ⊢; wr_omega) hedges'
        have hlast_eq : (a :: b :: tail).getLastD 0 = (b :: tail).getLastD 0 :=
          getLastD_cons_of_ne_nil (List.cons_ne_nil _ _)
        have ha_not : a ∉ w'.support := by rw [hw'_supp]; exact hnd_a
        dsimp only [List.headD_cons] at w' hw'_path hw'_supp ha_not ⊢
        rw [hlast_eq]
        refine ⟨SimpleGraph.Walk.cons hab w', SimpleGraph.Walk.IsPath.cons hw'_path ha_not, ?_⟩
        rw [SimpleGraph.Walk.support_cons, hw'_supp]

private lemma isABPath_to_xyPath {G : Graph} {V X Z : Finset ℕ} {P : Path}
    (hP : IsABPath G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ) P) :
    ∃ Q : G.XYPath X Z, Q.walk.support = P.verts ∧ ∀ w ∈ Q.walk.support, w ∈ V := by
  rcases hP with ⟨⟨hne, hnd, hlen, hV, hedges⟩, hfirst, hlast, _, _⟩
  obtain ⟨w, hw_path, hw_supp⟩ :=
    list_to_walk P.verts P.edges hne hnd hlen (fun i => let ⟨hm, _, hj⟩ := hedges i; ⟨hm, hj⟩)
  exact ⟨⟨P.verts.headD 0, P.verts.getLastD 0, hfirst, hlast, w, hw_path⟩,
    hw_supp, fun x hx => hV x (hw_supp ▸ hx)⟩

private lemma walk_to_path_in {G : Graph} {V : Set ℕ} :
    ∀ {u v : ℕ} (w : G.adj.Walk u v), w.IsPath → (∀ x ∈ w.support, x ∈ V) →
      ∃ P : Path, P.IsPathIn G V {j | j < G.m} ∧ P.verts = w.support ∧
        P.first = u ∧ P.last = v := by
  intro u v w
  induction w with
  | @nil a =>
    intro _ hV
    refine ⟨⟨[a], []⟩, ⟨List.cons_ne_nil _ _, List.nodup_singleton a, rfl, ?_, fun i => Fin.elim0 i⟩,
      rfl, rfl, rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    exact hV x (by simp [hx])
  | @cons a b c hab rest ih =>
    intro hpath hV
    have hnd := hpath.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrestV : ∀ x ∈ rest.support, x ∈ V := fun x hx => hV x (List.mem_cons_of_mem a hx)
    obtain ⟨P', ⟨hP'_ne, hP'_nd, hP'_len, hP'_V, hP'_E⟩, hP'_verts, hP'_first, hP'_last⟩ :=
      ih hpath.of_cons hrestV
    have ⟨_, e, he, hjoin⟩ := hab
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    refine ⟨⟨a :: P'.verts, j :: P'.edges⟩, ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩,
      congrArg (a :: ·) hP'_verts, rfl, ?_⟩
    · exact List.nodup_cons.mpr ⟨hP'_verts ▸ hnd.1, hP'_nd⟩
    · simp [hP'_len]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hV x (SimpleGraph.Walk.start_mem_support _)
      · exact hP'_V x hx
    · intro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨hj, hj, ?_⟩
        have hb : P'.verts.getD 0 0 = b := by
          have : P'.verts.headD 0 = b := hP'_first
          cases hvs : P'.verts with
          | nil => exact absurd hvs hP'_ne
          | cons y ys => simpa [hvs] using this
        change Joins G.edges[j] a (P'.verts.getD 0 0)
        rw [hje, hb]
        exact hjoin
      | succ i =>
        have hi' : i < P'.edges.length := by simpa using hi
        obtain ⟨hm, _, hj'⟩ := hP'_E ⟨i, hi'⟩
        exact ⟨hm, hm, by simpa using hj'⟩
    · change (a :: P'.verts).getLastD 0 = c
      rw [getLastD_cons_of_ne_nil hP'_ne]
      exact hP'_last

public section

/-! ## Bridge lemmas between `Flow` and `Bridge/Menger` -/

/-- A family of `k` pairwise vertex-disjoint `A–B` paths in `G[V]` gives
`G.HasDisjointPathsIn V A B k`. -/
theorem isDisjointABPaths_to_hasDisjointPathsIn {G : Graph} {V X Z : Finset ℕ} {ps : List Path}
    (hps : IsDisjointABPaths G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ) ps) :
    G.HasDisjointPathsIn V X Z ps.length := by
  classical
  have hex : ∀ i : Fin ps.length,
      ∃ Q : G.XYPath X Z, Q.walk.support = ps[i].verts ∧ ∀ w ∈ Q.walk.support, w ∈ V :=
    fun i => isABPath_to_xyPath (hps.1 ps[i] (List.getElem_mem i.2))
  choose Q hQ_supp hQ_V using hex
  refine ⟨Q, hQ_V, fun i j hij v hvi hvj => ?_⟩
  rw [hQ_supp i] at hvi
  rw [hQ_supp j] at hvj
  exact hps.2 i j hij v hvi hvj

/-- An `A–B` separator in `G[V]` (`IsABSeparator`) gives `G.IsSeparatorIn V A B S`. -/
theorem isABSeparator_to_isSeparatorIn {G : Graph} {V X Z S : Finset ℕ}
    (hS : IsABSeparator G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ) (S : Set ℕ)) :
    G.IsSeparatorIn V X Z S := by
  refine ⟨fun v hv => hS.1 hv, fun u hu v hv p hp hpV => ?_⟩
  obtain ⟨P, hP, hP_verts, hP_first, hP_last⟩ := walk_to_path_in p hp (fun x hx => hpV x hx)
  obtain ⟨w, hwP, hwS⟩ := hS.meets_path hP (hP_first ▸ hu) (hP_last ▸ hv)
  exact ⟨w, hP_verts ▸ hwP, hwS⟩

/-- Weak duality certifies minimality: an `(X, Z)`-separator `S` in `G[V]` accompanied by `S.card`
pairwise vertex-disjoint `(X, Z)`-paths in `G[V]` is a minimum separator (`G.IsMinSeparatorIn`). -/
theorem isMinSeparatorIn_of_separator_and_paths {G : Graph} {V X Z S : Finset ℕ}
    (hSep : G.IsSeparatorIn V X Z S) (hPaths : G.HasDisjointPathsIn V X Z S.card) :
    G.IsMinSeparatorIn V X Z S :=
  ⟨hSep, fun _ hS' => Graph.card_le_of_disjointPathsIn_and_separatorIn hPaths hS'⟩

/-! ## Main corollaries of `IsDisjointPathsAnswer` -/

/-- **Menger / induced-subgraph corollary of `IsDisjointPathsAnswer`**:
on an induced subgraph `G[V]` with terminal sets `X, Z`, a valid answer `out` of `disjointPaths`
yields either `G.HasDisjointPathsIn V X Z k` (encoded as `0 :: k :: ...`), or a duplicate-free
minimum `(X, Z)`-separator `S` (`G.IsMinSeparatorIn V X Z S.toFinset`, `S.toFinset.card < k`,
witnessed by `G.HasDisjointPathsIn V X Z S.toFinset.card`) together with its reachable side
`A_side` (`IsReachableSide`, encoded as `1 :: encList S ++ encList A_side`). -/
theorem isDisjointPathsAnswer_menger_in {G : Graph} {V X Z : Finset ℕ} {k : ℕ} {out : List ℕ}
    (h : IsDisjointPathsAnswer G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ) k out) :
    (∃ ps : List Path, IsDisjointABPaths G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ) ps ∧
      ps.length = k ∧ G.HasDisjointPathsIn V X Z k ∧
      out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ S A_side : List ℕ, S.Nodup ∧ A_side.Nodup ∧ S.toFinset.card < k ∧
      G.IsMinSeparatorIn V X Z S.toFinset ∧
      G.HasDisjointPathsIn V X Z S.toFinset.card ∧
      IsReachableSide G (V : Set ℕ) (X : Set ℕ) (Z : Set ℕ)
        (S.toFinset : Set ℕ) (A_side.toFinset : Set ℕ) ∧
      out = 1 :: encList S ++ encList A_side) := by
  rcases h with ⟨ps, hps, hlen, hout⟩ | ⟨S, A_side, hSnd, hAnd, hSlt, hSep, ⟨ps, hps, hpslen⟩, hReach, hout⟩
  · left
    exact ⟨ps, hps, hlen, hlen ▸ isDisjointABPaths_to_hasDisjointPathsIn hps, hout⟩
  · right
    have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup hSnd
    have hSset : (S.toFinset : Set ℕ) = {v | v ∈ S} := by ext v; simp
    have hAset : (A_side.toFinset : Set ℕ) = {v | v ∈ A_side} := by ext v; simp
    have hSepIn : G.IsSeparatorIn V X Z S.toFinset :=
      isABSeparator_to_isSeparatorIn (hSset.symm ▸ hSep)
    have hPathsIn : G.HasDisjointPathsIn V X Z S.toFinset.card := by
      rw [hcard, ← hpslen]
      exact isDisjointABPaths_to_hasDisjointPathsIn hps
    exact ⟨S, A_side, hSnd, hAnd, hcard ▸ hSlt,
      isMinSeparatorIn_of_separator_and_paths hSepIn hPathsIn,
      hPathsIn, hSset ▸ hAset ▸ hReach, hout⟩

/-- **Minimum-cut and cut-split corollary for Lemma 11.1 (`ordered`)**:
for a valid graph `H` on all vertices `V = Finset.range H.n` and terminal sets
`X, Z ⊆ Finset.range H.n`, a valid answer `out` of `disjointPaths` gives either
`H.HasDisjointPaths X Z k` (hence `k ≤ H.minCut X Z`), or a duplicate-free minimum separator `S`
and reachable side `A_side` with:
- `S.toFinset.card < k` and `S.toFinset.card = H.minCut X Z`,
- `H.SeparatesComponents X Z S.toFinset`,
- `H.HasDisjointPaths X Z S.toFinset.card`, and
- `H.IsCutSplit (Finset.range H.n) X Z A B` with `A = A_side.toFinset`,
  `B = (Finset.range H.n \ A) ∪ S.toFinset`, and `A ∩ B = S.toFinset`. -/
theorem isDisjointPathsAnswer_minCut_ordered {H : Graph} (hH : H.IsValid)
    {X Z : Finset ℕ} (hX : X ⊆ Finset.range H.n) (hZ : Z ⊆ Finset.range H.n)
    {k : ℕ} {out : List ℕ}
    (h : IsDisjointPathsAnswer H (Finset.range H.n : Set ℕ) (X : Set ℕ) (Z : Set ℕ) k out) :
    (H.HasDisjointPaths X Z k ∧ k ≤ H.minCut X Z ∧
      ∃ ps : List Path, IsDisjointABPaths H (Finset.range H.n : Set ℕ) (X : Set ℕ) (Z : Set ℕ) ps ∧
        ps.length = k ∧ out = 0 :: ps.length :: ps.flatMap Path.encode) ∨
    (∃ S A_side : List ℕ, S.Nodup ∧ A_side.Nodup ∧
      S.toFinset.card < k ∧
      S.toFinset.card = H.minCut X Z ∧
      H.SeparatesComponents X Z S.toFinset ∧
      H.HasDisjointPaths X Z S.toFinset.card ∧
      H.IsCutSplit (Finset.range H.n) X Z A_side.toFinset
        ((Finset.range H.n \ A_side.toFinset) ∪ S.toFinset) ∧
      A_side.toFinset ∩ ((Finset.range H.n \ A_side.toFinset) ∪ S.toFinset) = S.toFinset ∧
      out = 1 :: encList S ++ encList A_side) := by
  rcases isDisjointPathsAnswer_menger_in h with
    ⟨ps, hps, hlen, hPathsIn, hout⟩ |
    ⟨S, A_side, hSnd, hAnd, hSlt, hMinSep, hPathsIn, hReach, hout⟩
  · left
    have hPaths : H.HasDisjointPaths X Z k := hPathsIn.toHasDisjointPaths
    have hle : k ≤ H.minCut X Z := (H.hasDisjointPaths_iff_le_minCut hH hX hZ).mp hPaths
    exact ⟨hPaths, hle, ps, hps, hlen, hout⟩
  · right
    have hSep : H.IsSeparator X Z S.toFinset := (H.isSeparatorIn_range_iff hH hX).mp hMinSep.1
    have hSepComp : H.SeparatesComponents X Z S.toFinset :=
      (H.separatesComponents_iff_isSeparator hH hX hZ).mpr hSep
    have hPaths : H.HasDisjointPaths X Z S.toFinset.card := hPathsIn.toHasDisjointPaths
    have hcard_le : S.toFinset.card ≤ H.minCut X Z :=
      (H.hasDisjointPaths_iff_le_minCut hH hX hZ).mp hPaths
    have hmin_le : H.minCut X Z ≤ S.toFinset.card := H.minCut_le_of_separatesComponents hSepComp
    have hcard_eq : S.toFinset.card = H.minCut X Z := le_antisymm hcard_le hmin_le
    rcases hReach with ⟨hSA, hAV, hVA, hVB, hNoEdge⟩
    wr_set A := A_side.toFinset
    wr_set B := (Finset.range H.n \ A) ∪ S.toFinset
    have hSA_fin : S.toFinset ⊆ A := fun v hv => hSA hv
    have hAV_fin : A ⊆ Finset.range H.n := fun v hv => hAV hv
    have hAB_union : A ∪ B = Finset.range H.n := by
      ext v
      simp only [B, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hvA | ⟨hvV, _⟩ | hvS)
        · exact hAV_fin hvA
        · exact hvV
        · exact hAV_fin (hSA_fin hvS)
      · intro hvV
        by_cases hvA : v ∈ A
        · exact Or.inl hvA
        · exact Or.inr (Or.inl ⟨hvV, hvA⟩)
    have hAB_inter : A ∩ B = S.toFinset := by
      ext v
      simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvA, ⟨_, hnotA⟩ | hvS⟩
        · exact absurd hvA hnotA
        · exact hvS
      · intro hvS
        exact ⟨hSA_fin hvS, Or.inr hvS⟩
    have hX_sub : X ⊆ A := fun v hvX => hVA ⟨hX hvX, hvX⟩
    have hZ_sub : Z ⊆ B := by
      intro v hvZ
      simp only [B, Finset.mem_union, Finset.mem_sdiff]
      by_cases hvA : v ∈ A
      · exact Or.inr (hVB v (hZ hvZ) hvZ hvA)
      · exact Or.inl ⟨hZ hvZ, hvA⟩
    have hno : ∀ u ∈ A \ B, ∀ v ∈ B \ A, ¬ H.adj.Adj u v := by
      intro u hu v hv
      simp only [B, Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hu hv
      have huA : u ∈ A := hu.1
      have huNotS : u ∉ S.toFinset := hu.2.2
      have hvV : v ∈ Finset.range H.n := by
        rcases hv.1 with ⟨hvV, _⟩ | hvS
        · exact hvV
        · exact absurd (hSA_fin hvS) hv.2
      have hvNotA : v ∉ A := hv.2
      exact hNoEdge u ⟨huA, huNotS⟩ v ⟨hvV, hvNotA⟩
    have hSplit : H.IsCutSplit (Finset.range H.n) X Z A B :=
      ⟨hAB_union, hX_sub, hZ_sub, hno, hAB_inter.symm ▸ hcard_eq⟩
    exact ⟨S, A_side, hSnd, hAnd, hSlt, hcard_eq, hSepComp, hPaths, hSplit, hAB_inter, hout⟩

/-! ## Mark-array helpers for `Finset ℕ` inputs -/

theorem markSet_replicate_one (n : ℕ) :
    markSet (List.replicate n 1) = (Finset.range n : Set ℕ) := by
  ext v
  simp only [markSet, Set.mem_ofPred_eq, List.length_replicate, Finset.coe_range, Set.mem_Iio]
  constructor
  · exact And.left
  · intro hv
    refine ⟨hv, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
    wr_omega

end

end MinorDecomp.Flow
