module

public import MinorDecomp.Society.CylMath1
public import MinorDecomp.Society.Compact
public import MinorDecomp.Society.PieceDecomp
public import MinorDecomp.Rim.Defs
public import MinorDecomp.Rim.Theorem91
import MinorDecomp.Folio.Exchange
import MinorDecomp.Rim.PlanarOps
import MinorDecomp.Bridge.RuralSphere
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.1 (`Cylinder`) — Transfer, `RimHypotheses`, and Loop Padding

This file supplies the second half of the pure mathematical foundations for **Lemma 8.1
(`Cylinder`)** of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`exchange_improperCrooked_iff`**: substituting pieces with identical `terminalFolio` preserves
   existence of an improper crooked transaction of order `u` on any society vertex list
   `Ω ⊆ C.verts` (via Lemma 14.2, `lemma_14_2_terminalPartitions`).
2. **`not_rimAug_embedsIn_of_hasProperCross`**: if `(T, Ω)` has a proper cross, then
   `rimAugGraph T Ω` contains `K_5` as a minor (contracting the four arcs of `C_Ω` together with
   the two crossing paths and the outer hub `T.n`), hence `¬ (rimAugGraph T Ω).EmbedsIn 2 True`
   by `not_k5_minor_of_planar`.
3. **`smallBoundaryBagBound_of_compaction_torso`**: given a reduced graph `J` of `(G, Ω)` at
   `k = 2 * d + 2` (piece order `≤ M`) and a 4-linked bag `B` of `J` with clique torso `T` on
   `B'`, proves `SmallBoundaryBagBound T Ω_T d (3 * (2 * k - 2 + M))` via a
   star tree decomposition on `J_σ` whose bags have each `x ∉ B'` replaced by its `≤ 3` terminals in
   `B'`.
4. **`padLoops`, `rimHypotheses_padLoops`, `unpadRimAnswer`, `unpadRimAnswer_isValid`**: padding
   `T` with `pad` loops at `Ω[0]` preserves all six hypotheses of `RimHypotheses T Ω d b` while
   enforcing `N ≤ (padLoops T Ω pad).size`, and any permitted pair on `padLoops T Ω pad` un-pads
   directly to a valid `RimAnswer` on `(T, Ω, d)`.
5. **`rimHypotheses_of_compaction_torso`**: combines `rs9Improper`, `exists_cylindrical_of_simpleShadow`,
   `not_rimAug_embedsIn_of_hasProperCross`, `smallBoundaryBagBound_of_compaction_torso`, and
   `rimHypotheses_padLoops` to discharge all preconditions of `FindRim` in Lemma 8.1.
-/

namespace MinorDecomp

/-! ## Section 1: Improper crooked transaction transfer via Lemma 14.2 -/

private lemma seg_mem_sites {Ω : List ℕ} {A : Set ℕ} (hA : IsSegment Ω A) {v : ℕ} (hv : v ∈ A) :
    v ∈ Ω := by
  obtain ⟨i, len, hlen, rfl⟩ := hA
  obtain ⟨j, hj, rfl⟩ := hv
  have hpos : 0 < Ω.length := by wr_omega
  have hmod := Nat.mod_lt (i + j) hpos
  rw [List.getD_eq_getElem _ _ hmod]
  exact List.getElem_mem hmod

private lemma path_first_mem {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases h : P.verts with
  | nil => exact (hne h).elim
  | cons a tl => simp [Path.first, h]

private lemma path_last_mem {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  have hgl : ∀ l : List ℕ, ∀ h : l ≠ [], l.getLastD 0 = l.getLast h := by
    intro l h; induction l with
    | nil => exact (h rfl).elim
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b t' => exact ih (List.cons_ne_nil b t')
  rw [hgl _ hne]
  exact List.getLast_mem hne

private lemma walk_support_connected_aux {G : Graph} (hG : G.IsValid) {a b : ℕ}
    (w : G.adj.Walk a b) (ha : a < G.n) :
    (∀ v ∈ w.support.toFinset, v < G.n) ∧ G.IsConnectedSet (w.support.toFinset : Set ℕ) := by
  have hlt : ∀ {u v : ℕ} (q : G.adj.Walk u v), u < G.n → ∀ z ∈ q.support, z < G.n := by
    intro u v q hu z hz
    induction q with
    | nil => simp at hz; exact hz ▸ hu
    | @cons x y _ hxy _ ih =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · exact ih (hG.adj_lt hxy).2 hz'
  refine ⟨fun v hv => hlt w ha v (List.mem_toFinset.mp hv), ?_⟩
  let S : Finset ℕ := w.support.toFinset
  have hreach : ∀ {u v : ℕ} (q : G.adj.Walk u v) (hq : ∀ x ∈ q.support, x ∈ S)
      (z : ℕ) (hz : z ∈ q.support),
      (G.adj.induce (S : Set ℕ)).Reachable ⟨u, hq u q.start_mem_support⟩ ⟨z, hq z hz⟩ := by
    intro u v q hq z hz
    induction q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact SimpleGraph.Reachable.refl _
    | @cons x y _ hxy rest ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact SimpleGraph.Reachable.refl _
      · have hstep : (G.adj.induce (S : Set ℕ)).Adj ⟨x, hq x (by simp)⟩ ⟨y, hq y (by simp)⟩ := hxy
        exact hstep.reachable.trans (ih (fun t ht => hq t (by simp [ht])) hz')
  refine { preconnected := fun x y => ?_, nonempty := ⟨⟨a, List.mem_toFinset.mpr w.start_mem_support⟩⟩ }
  have hq : ∀ t ∈ w.support, t ∈ S := fun t ht => List.mem_toFinset.mpr ht
  exact (hreach w hq x.1 (List.mem_toFinset.mp x.2)).symm.trans
    (hreach w hq y.1 (List.mem_toFinset.mp y.2))

public section

/-- Exchanging pieces with equal terminal partitions preserves the existence of an improper crooked
transaction of order `u` on any society vertex list `Ω` contained in the shared context. -/
theorem exchange_improperCrooked_iff {ι : Type} {G₁ G₂ : Graph} {C : Context}
    {ports : ι → Finset ℕ} {P₁ P₂ : ∀ i : ι, Piece (ports i)}
    (hG₁ : G₁.IsValid) (hG₂ : G₂.IsValid)
    (A₁ : Assembly G₁ C ports P₁) (A₂ : Assembly G₂ C ports P₂)
    (hterm : ∀ i : ι, (P₁ i).terminalFolio = (P₂ i).terminalFolio)
    {Ω : List ℕ} (hΩ : Ω.toFinset ⊆ C.verts) (u : ℕ) :
    (∃ T : Transaction, T.IsImproperTransaction ⟨G₁, Ω⟩ ∧ T.IsCrooked Ω ∧ T.paths.length = u) ↔
    (∃ T : Transaction, T.IsImproperTransaction ⟨G₂, Ω⟩ ∧ T.IsCrooked Ω ∧ T.paths.length = u) := by
  classical
  have hdir : ∀ {H₁ H₂ : Graph} {Q₁ Q₂ : ∀ i : ι, Piece (ports i)},
      H₁.IsValid → H₂.IsValid →
      Assembly H₁ C ports Q₁ → Assembly H₂ C ports Q₂ →
      (∀ i, (Q₁ i).terminalFolio = (Q₂ i).terminalFolio) →
      (∃ T : Transaction, T.IsImproperTransaction ⟨H₁, Ω⟩ ∧ T.IsCrooked Ω ∧ T.paths.length = u) →
      (∃ T : Transaction, T.IsImproperTransaction ⟨H₂, Ω⟩ ∧ T.IsCrooked Ω ∧ T.paths.length = u) := by
    intro H₁ H₂ Q₁ Q₂ hH₁ hH₂ B₁ B₂ htf ⟨T, hT, hcr, hlen⟩
    obtain ⟨hpaths, hdisj, A, B, hA, hB, hAB, hends⟩ := hT
    let Z : Finset ℕ := T.ends.toFinset
    have hZ_sub : Z ⊆ C.verts := by
      intro z hz
      apply hΩ
      rw [List.mem_toFinset] at hz ⊢
      simp only [Transaction.ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain ⟨P, hP, rfl | rfl⟩ := hz
      · rcases hends P hP with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact seg_mem_sites hA ha
        · exact seg_mem_sites hB hb
      · rcases hends P hP with ⟨_, hb⟩ | ⟨_, ha⟩
        · exact seg_mem_sites hB hb
        · exact seg_mem_sites hA ha
    let S : Fin T.paths.length → Finset ℕ := fun i => T.paths[i].verts.toFinset
    let blk : Fin T.paths.length → Finset ℕ := fun i => S i ∩ Z
    have hblk_eq : ∀ i : Fin T.paths.length, blk i = {T.paths[i].first, T.paths[i].last} := by
      intro i; ext z
      simp only [blk, S, Z, Finset.mem_inter, List.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton, Transaction.ends, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hz1, P, hP, rfl | rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
          by_cases hij : i = ⟨j, hj⟩
          · subst hij; exact Or.inl rfl
          · exfalso; exact hdisj i ⟨j, hj⟩ hij _ hz1 (path_first_mem (hpaths _ (List.getElem_mem hj)).1)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
          by_cases hij : i = ⟨j, hj⟩
          · subst hij; exact Or.inr rfl
          · exfalso; exact hdisj i ⟨j, hj⟩ hij _ hz1 (path_last_mem (hpaths _ (List.getElem_mem hj)).1)
      · rintro (rfl | rfl)
        · exact ⟨path_first_mem (hpaths _ (List.getElem_mem i.2)).1,
            T.paths[i], List.getElem_mem i.2, Or.inl rfl⟩
        · exact ⟨path_last_mem (hpaths _ (List.getElem_mem i.2)).1,
            T.paths[i], List.getElem_mem i.2, Or.inr rfl⟩
    have hS_disj : ∀ i j : Fin T.paths.length, i ≠ j → Disjoint (S i) (S j) := fun i j hij => by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hdisj i j hij v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
    have hblk_ne : ∀ i, (blk i).Nonempty := fun i => by rw [hblk_eq i]; exact ⟨T.paths[i].first, by simp⟩
    have hblk_inj : Function.Injective blk := fun i j hij => by
      by_contra hne
      obtain ⟨v, hv⟩ := hblk_ne i
      exact Finset.disjoint_left.mp (hS_disj i j hne)
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp (hij ▸ hv)).1
    let tp : TerminalPartition Z := {
      blocks := Finset.univ.image blk
      subset := fun b hb => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact Finset.inter_subset_right
      nonempty := fun b hb => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact hblk_ne i
      pairwiseDisjoint := fun b₁ hb₁ b₂ hb₂ hne => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
        exact (hS_disj i j (fun h => hne (by rw [h]))).mono Finset.inter_subset_left Finset.inter_subset_left
    }
    have hreal₁ : tp.Realizes H₁ := by
      let Bfn : Finset ℕ → Finset ℕ := fun b =>
        if h : ∃ i : Fin T.paths.length, blk i = b then S h.choose else ∅
      have hBfn_eq : ∀ i, Bfn (blk i) = S i := fun i => by
        have hex : ∃ j, blk j = blk i := ⟨i, rfl⟩
        simp only [Bfn, dite_eq_left hex]; rw [hblk_inj hex.choose_spec]
      refine ⟨Bfn, ?_, ?_, ?_, ?_⟩
      · intro b hb v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i] at hv
        exact (hpaths _ (List.getElem_mem i.2)).2.2.2.1 v (List.mem_toFinset.mp hv)
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i]
        obtain ⟨w, _, hw_supp⟩ := societyPath_to_walk (hpaths _ (List.getElem_mem i.2))
        have hconn := (walk_support_connected_aux hH₁ w
          ((hpaths _ (List.getElem_mem i.2)).2.2.2.1 _ (path_first_mem (hpaths _ (List.getElem_mem i.2)).1))).2
        rwa [hw_supp] at hconn
      · intro b₁ hb₁ b₂ hb₂ hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb₁
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb₂
        rw [hBfn_eq i, hBfn_eq j]
        exact hS_disj i j (fun h => hne (by rw [h]))
      · intro b hb
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hBfn_eq i]
    have htp_eq := lemma_14_2_terminalPartitions B₁ B₂ hZ_sub htf
    have hreal₂ : tp.Realizes H₂ := by
      have : tp ∈ terminalPartitions H₁ Z := hreal₁
      rwa [htp_eq] at this
    obtain ⟨B₂_br, _, hB₂_conn, hB₂_disj, hB₂_inter⟩ := hreal₂
    have hex_path : ∀ i : Fin T.paths.length,
        ∃ Q : Path, Q.IsPathIn H₂ {v | v < H₂.n} {j | j < H₂.m} ∧
          Q.first = T.paths[i].first ∧ Q.last = T.paths[i].last ∧
          ∀ v ∈ Q.verts, v ∈ B₂_br (blk i) := by
      intro i
      have hbi : blk i ∈ tp.blocks := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hf_in : T.paths[i].first ∈ B₂_br (blk i) := by
        have h1 : T.paths[i].first ∈ blk i := by rw [hblk_eq i]; simp
        exact (Finset.mem_inter.mp ((hB₂_inter _ hbi).symm ▸ h1)).1
      have hl_in : T.paths[i].last ∈ B₂_br (blk i) := by
        have h1 : T.paths[i].last ∈ blk i := by rw [hblk_eq i]; simp
        exact (Finset.mem_inter.mp ((hB₂_inter _ hbi).symm ▸ h1)).1
      obtain ⟨w⟩ := (hB₂_conn _ hbi).preconnected ⟨_, hf_in⟩ ⟨_, hl_in⟩
      let emb := SimpleGraph.Embedding.induce (G := H₂.adj) (B₂_br (blk i) : Set ℕ)
      let wp := (w.map emb.toHom).toPath
      have hfirst_lt : T.paths[i].first < H₂.n :=
        B₂.ctx_lt _ (hZ_sub (by
          have h1 : T.paths[i].first ∈ blk i := by rw [hblk_eq i]; simp
          exact (Finset.mem_inter.mp h1).2))
      obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath hH₂ wp.1 wp.2 hfirst_lt
      refine ⟨Q, hQ, hQf, hQl, fun v hv => ?_⟩
      rw [hQv] at hv
      have hv' := SimpleGraph.Walk.support_toPath_subset_support _ hv
      have hsupp : ∀ {a b : (B₂_br (blk i) : Set ℕ)}
          (q : (H₂.adj.induce (B₂_br (blk i) : Set ℕ)).Walk a b),
          ∀ x ∈ (q.map emb.toHom).support, x ∈ B₂_br (blk i) := by
        intro a b q; induction q with
        | @nil x => intro z hz; simp at hz; exact hz ▸ x.2
        | @cons x y _ _ rest ih =>
          intro z hz; simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons,
            List.mem_cons] at hz
          rcases hz with rfl | hz; exact x.2; exact ih z hz
      exact hsupp w v hv'
    choose Q hQ_in hQ_f hQ_l hQ_sub using hex_path
    let T' : Transaction := ⟨List.ofFn Q⟩
    have hT'_ends : T'.ends = T.ends := by
      simp only [Transaction.ends, T']
      have heq : (List.ofFn Q).flatMap (fun P => [P.first, P.last]) =
          (List.finRange T.paths.length).flatMap (fun i => [T.paths[i].first, T.paths[i].last]) := by
        rw [List.ofFn_eq_map, List.flatMap_map]
        exact List.flatMap_congr fun i _ => by simp [hQ_f i, hQ_l i]
      rw [heq]
      conv_rhs => rw [← List.ofFn_getElem (xs := T.paths), List.ofFn_eq_map, List.flatMap_map]
      rfl
    refine ⟨T', ⟨?_, ?_, A, B, hA, hB, hAB, ?_⟩, ?_, by simp [T', hlen]⟩
    · intro P hP
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      exact hQ_in i
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
      have hi' : i < T.paths.length := by simpa [T'] using hi
      have hj' : j < T.paths.length := by simpa [T'] using hj
      have hij' : (⟨i, hi'⟩ : Fin T.paths.length) ≠ ⟨j, hj'⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
      simp only [T', Fin.getElem_fin, List.getElem_ofFn] at hvi hvj
      have hbi : blk ⟨i, hi'⟩ ∈ tp.blocks := Finset.mem_image.mpr ⟨⟨i, hi'⟩, Finset.mem_univ _, rfl⟩
      have hbj : blk ⟨j, hj'⟩ ∈ tp.blocks := Finset.mem_image.mpr ⟨⟨j, hj'⟩, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp (hB₂_disj _ hbi _ hbj (fun h => hij' (hblk_inj h)))
        (hQ_sub ⟨i, hi'⟩ v hvi) (hQ_sub ⟨j, hj'⟩ v hvj)
    · intro P hP
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      rw [hQ_f i, hQ_l i]
      exact hends _ (List.getElem_mem i.2)
    · intro P hP
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      rw [hT'_ends, hQ_f i, hQ_l i]
      exact hcr _ (List.getElem_mem i.2)
  exact ⟨hdir hG₁ hG₂ A₁ A₂ hterm, hdir hG₂ hG₁ A₂ A₁ (fun i => (hterm i).symm)⟩

end

/-! ## Section 2: Proper cross implies `K_5` minor in `rimAugGraph` (hence nonplanarity) -/

/-- Vertices of the cyclic arc of `Ω` starting at index `s` and advancing `k` steps (`k` vertices). -/
private def cycArc (Ω : List ℕ) (s len : ℕ) : List ℕ :=
  (List.range len).map fun j => Ω.getD ((s + j) % Ω.length) 0

private lemma mem_cycArc_iff {Ω : List ℕ} (hpos : 0 < Ω.length) (s len v : ℕ) :
    v ∈ cycArc Ω s len ↔ ∃ j < len, Ω[(s + j) % Ω.length]'(Nat.mod_lt _ hpos) = v := by
  simp only [cycArc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]⟩

private lemma cycArc_connected_rimAug {T : Graph} {Ω : List ℕ}
    (hΩ_nd : Ω.Nodup) (hΩ_len : 4 ≤ Ω.length) {s len : ℕ} (hlen_pos : 0 < len) (hlen_le : len ≤ Ω.length) :
    (rimAugGraph T Ω).IsConnectedSet {v | v ∈ cycArc Ω s len} := by
  have hpos : 0 < Ω.length := by wr_omega
  have h0_mem : Ω[s % Ω.length]'(Nat.mod_lt _ hpos) ∈ cycArc Ω s len :=
    (mem_cycArc_iff hpos s len _).mpr ⟨0, hlen_pos, by simp⟩
  have hreach : ∀ j (hj : j < len),
      ((rimAugGraph T Ω).adj.induce {v | v ∈ cycArc Ω s len}).Reachable
        ⟨Ω[s % Ω.length]'(Nat.mod_lt _ hpos), h0_mem⟩
        ⟨Ω[(s + j) % Ω.length]'(Nat.mod_lt _ hpos),
          (mem_cycArc_iff hpos s len _).mpr ⟨j, hj, rfl⟩⟩ := by
    intro j
    induction j with
    | zero =>
      intro _; simp only [Nat.add_zero]; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk1 : k < len := by wr_omega
      have hidx1 : (s + k) % Ω.length < Ω.length := Nat.mod_lt _ hpos
      have hidx2 : ((s + k) % Ω.length + 1) % Ω.length = (s + (k + 1)) % Ω.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hne_idx : (s + k) % Ω.length ≠ (s + (k + 1)) % Ω.length := by
        intro hEq
        have h1 : (s + k) % Ω.length + 1 = (s + k) % Ω.length + 1 := rfl
        by_cases hlt : (s + k) % Ω.length + 1 < Ω.length
        · rw [← hidx2, Nat.mod_eq_of_lt hlt] at hEq; wr_omega
        · have : (s + k) % Ω.length + 1 = Ω.length := by wr_omega
          rw [← hidx2, this, Nat.mod_self] at hEq; wr_omega
      have hne_v : Ω[(s + k) % Ω.length]'hidx1 ≠ Ω[(s + (k + 1)) % Ω.length]'(Nat.mod_lt _ hpos) :=
        fun h => hne_idx ((List.Nodup.getElem_inj_iff hΩ_nd).mp h)
      have hadj : (rimAugGraph T Ω).adj.Adj
          (Ω[(s + k) % Ω.length]'hidx1) (Ω[(s + (k + 1)) % Ω.length]'(Nat.mod_lt _ hpos)) := by
        refine ⟨hne_v, (rimAugGraph T Ω).edge ⟨T.m + (s + k) % Ω.length, by rw [rimAugGraph_m]; wr_omega⟩,
          List.getElem_mem _, ?_⟩
        rw [rimAugGraph_edge_flagged hidx1]
        left; exact ⟨rfl, by simp [hidx2]⟩
      exact (ih hk1).trans (SimpleGraph.Adj.reachable hadj)
  refine { nonempty := ⟨⟨_, h0_mem⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨ja, hja, ha⟩ := (mem_cycArc_iff hpos s len a.1).mp a.2
  obtain ⟨jb, hjb, hb⟩ := (mem_cycArc_iff hpos s len b.1).mp b.2
  have ha' : a = ⟨Ω[(s + ja) % Ω.length]'(Nat.mod_lt _ hpos), (mem_cycArc_iff hpos s len _).mpr ⟨ja, hja, rfl⟩⟩ :=
    Subtype.ext ha.symm
  have hb' : b = ⟨Ω[(s + jb) % Ω.length]'(Nat.mod_lt _ hpos), (mem_cycArc_iff hpos s len _).mpr ⟨jb, hjb, rfl⟩⟩ :=
    Subtype.ext hb.symm
  rw [ha', hb']
  exact (hreach ja hja).symm.trans (hreach jb hjb)

private lemma path_dropLast_connected_rimAug {T : Graph} {Ω : List ℕ} {P : Path}
    (hP : P.IsPathIn T {v | v < T.n} {j | j < T.m}) (hge : 2 ≤ P.verts.length) :
    (rimAugGraph T Ω).IsConnectedSet {v | v ∈ P.verts.dropLast} := by
  have hdl_len : P.verts.dropLast.length = P.verts.length - 1 := by simp
  have hdl_pos : 0 < P.verts.dropLast.length := by wr_omega
  have h0_mem : P.verts[0]'(by wr_omega) ∈ P.verts.dropLast := by
    have h := List.getElem_mem hdl_pos
    rwa [List.getElem_dropLast] at h
  have hreach : ∀ k (hk : k < P.verts.dropLast.length),
      ((rimAugGraph T Ω).adj.induce {v | v ∈ P.verts.dropLast}).Reachable
        ⟨P.verts[0]'(by wr_omega), h0_mem⟩
        ⟨P.verts[k]'(by wr_omega), by
          have h := List.getElem_mem hk; rwa [List.getElem_dropLast] at h⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hm1 : m < P.verts.dropLast.length := by wr_omega
      have hme : m < P.edges.length := by have := hP.2.2.1; wr_omega
      obtain ⟨he_lt, _, hjoin⟩ := hP.2.2.2.2 ⟨m, hme⟩
      have hvlen := hP.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hjoin
      have hne : P.verts[m]'(by wr_omega) ≠ P.verts[m + 1]'(by wr_omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; wr_omega
      have hadj : (rimAugGraph T Ω).adj.Adj (P.verts[m]'(by wr_omega)) (P.verts[m + 1]'(by wr_omega)) :=
        rimAugGraph_adj_of_J ⟨hne, T.edge ⟨P.edges[m]'hme, he_lt⟩, List.getElem_mem he_lt, hjoin⟩
      exact (ih hm1).trans (SimpleGraph.Adj.reachable hadj)
  refine { nonempty := ⟨⟨_, h0_mem⟩⟩, preconnected := fun a b => ?_ }
  obtain ⟨ia, hia, ha⟩ := List.getElem_of_mem a.2
  obtain ⟨ib, hib, hb⟩ := List.getElem_of_mem b.2
  rw [List.getElem_dropLast] at ha hb
  have ha' : a = ⟨P.verts[ia]'(by wr_omega), by have h := List.getElem_mem hia; rwa [List.getElem_dropLast] at h⟩ :=
    Subtype.ext ha.symm
  have hb' : b = ⟨P.verts[ib]'(by wr_omega), by have h := List.getElem_mem hib; rwa [List.getElem_dropLast] at h⟩ :=
    Subtype.ext hb.symm
  rw [ha', hb']
  exact (hreach ia hia).symm.trans (hreach ib hib)

private lemma connectedSet_union_of_inter {G : Graph} {A B : Set ℕ}
    (hA : G.IsConnectedSet A) (hB : G.IsConnectedSet B) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) :
    G.IsConnectedSet (A ∪ B) := by
  have hEmbA : ∀ a : A, (G.adj.induce (A ∪ B)).Reachable ⟨x, Or.inl hxA⟩ ⟨a.1, Or.inl a.2⟩ := fun a => by
    obtain ⟨w⟩ := hA.preconnected ⟨x, hxA⟩ a
    let f : SimpleGraph.Hom (G.adj.induce A) (G.adj.induce (A ∪ B)) :=
      ⟨fun y => ⟨y.1, Or.inl y.2⟩, fun h => h⟩
    exact ⟨w.map f⟩
  have hEmbB : ∀ b : B, (G.adj.induce (A ∪ B)).Reachable ⟨x, Or.inl hxA⟩ ⟨b.1, Or.inr b.2⟩ := fun b => by
    obtain ⟨w⟩ := hB.preconnected ⟨x, hxB⟩ b
    let f : SimpleGraph.Hom (G.adj.induce B) (G.adj.induce (A ∪ B)) :=
      ⟨fun y => ⟨y.1, Or.inr y.2⟩, fun h => h⟩
    exact ⟨w.map f⟩
  refine { nonempty := ⟨⟨x, Or.inl hxA⟩⟩, preconnected := fun u v => ?_ }
  have hto : ∀ z : (A ∪ B : Set ℕ), (G.adj.induce (A ∪ B)).Reachable ⟨x, Or.inl hxA⟩ z := fun ⟨z, hz⟩ => by
    rcases hz with hzA | hzB
    · exact hEmbA ⟨z, hzA⟩
    · exact hEmbB ⟨z, hzB⟩
  exact (hto u).symm.trans (hto v)

public section

/-- If a valid society `(T, Ω)` (`4 ≤ |Ω|`) has a proper cross, then its wheel-augmented graph
`rimAugGraph T Ω` contains `K_5` as a minor and therefore does not embed in the sphere. -/
theorem not_rimAug_embedsIn_of_hasProperCross {T : Graph} {Ω : List ℕ}
    (hS : (Society.mk T Ω).IsValid) (hΩ4 : 4 ≤ Ω.length)
    (hcr : (Society.mk T Ω).HasProperCross) :
    ¬ (rimAugGraph T Ω).EmbedsIn 2 True := by
  classical
  intro hplan
  apply not_k5_minor_of_planar (rimAugGraph_isValid hS) hplan
  obtain ⟨P₁, P₂, ⟨hP₁, hprop₁⟩, ⟨hP₂, hprop₂⟩, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcross⟩ := hcr
  -- Swap `P₂` orientation if needed so cyclic order around `Ω` is `a₁ < b₁ < a₂ < b₂`.
  have hord_ex : ∃ (Q₁ Q₂ : Path),
      (Q₁.IsPathIn T {v | v < T.n} {j | j < T.m} ∧ ∀ v ∈ Q₁.inner, v ∉ Ω) ∧
      (Q₂.IsPathIn T {v | v < T.n} {j | j < T.m} ∧ ∀ v ∈ Q₂.inner, v ∉ Ω) ∧
      (∀ v, v ∈ Q₁.verts → v ∉ Q₂.verts) ∧
      Q₁.first ≠ Q₁.last ∧ Q₂.first ≠ Q₂.last ∧
      Q₁.first ∈ Ω ∧ Q₁.last ∈ Ω ∧ Q₂.first ∈ Ω ∧ Q₂.last ∈ Ω ∧
      CyclicBetween (Ω.idxOf Q₁.first) (Ω.idxOf Q₁.last) (Ω.idxOf Q₂.first) ∧
      CyclicBetween (Ω.idxOf Q₁.last) (Ω.idxOf Q₁.first) (Ω.idxOf Q₂.last) := by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨P₁, P₂, ⟨hP₁, hprop₁⟩, ⟨hP₂, hprop₂⟩, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, h1, h2⟩
    · -- Reverse `P₂`
      let Q₂ : Path := ⟨P₂.verts.reverse, P₂.edges.reverse⟩
      have hQ₂_ne : Q₂.verts ≠ [] := by simp [Q₂, hP₂.1]
      have hQ₂_f : Q₂.first = P₂.last := by
        unfold Path.first Path.last Q₂
        have h1 : ∀ (l : List ℕ) (d₁ d₂ : ℕ), l ≠ [] → l.reverse.headD d₁ = l.getLastD d₂ := by
          intro l; induction l with
          | nil => intro _ _ h; exact (h rfl).elim
          | cons a tl ih =>
            intro d₁ d₂ _
            cases tl with
            | nil => rfl
            | cons b tl' =>
              have hhd : ∀ (l₁ l₂ : List ℕ) (d : ℕ), l₁ ≠ [] → (l₁ ++ l₂).headD d = l₁.headD d := by
                intro l₁ l₂ d hl; cases l₁ with | nil => exact (hl rfl).elim | cons _ _ => rfl
              rw [List.reverse_cons, List.getLastD_cons, hhd _ _ _ (by simp)]
              exact ih d₁ a (List.cons_ne_nil b tl')
        exact h1 P₂.verts 0 0 hP₂.1
      have hQ₂_l : Q₂.last = P₂.first := by
        unfold Path.first Path.last Q₂
        have h1 : ∀ l : List ℕ, l ≠ [] → l.reverse.getLastD 0 = l.headD 0 := by
          intro l h; cases l with
          | nil => exact (h rfl).elim
          | cons a tl => simp [List.reverse_cons]
        exact h1 P₂.verts hP₂.1
      have hQ₂_in : Q₂.IsPathIn T {v | v < T.n} {j | j < T.m} := by
        refine ⟨hQ₂_ne, by simp [Q₂, hP₂.2.1], by simp [Q₂, hP₂.2.2.1],
          fun v hv => hP₂.2.2.2.1 v (by simpa [Q₂] using hv), ?_⟩
        intro ⟨k, hk⟩
        have hk' : k < P₂.edges.length := by simpa [Q₂] using hk
        let k' := P₂.edges.length - 1 - k
        have hk'_lt : k' < P₂.edges.length := by wr_omega
        obtain ⟨hm, hme, hjoin⟩ := hP₂.2.2.2.2 ⟨k', hk'_lt⟩
        have hge : Q₂.edges[k]'hk = P₂.edges[k']'hk'_lt := by
          simp [Q₂, List.getElem_reverse, k']
        refine ⟨by rw [Fin.getElem_fin, hge]; exact hm, by rw [Fin.getElem_fin, hge]; exact hme, ?_⟩
        have hvlen := hP₂.2.2.1
        have h1 : Q₂.verts.getD k 0 = P₂.verts.getD (k' + 1) 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [Q₂]; wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          simp only [Q₂, List.getElem_reverse]; congr 1; wr_omega
        have h2 : Q₂.verts.getD (k + 1) 0 = P₂.verts.getD k' 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [Q₂]; wr_omega),
            List.getD_eq_getElem _ _ (by wr_omega)]
          simp only [Q₂, List.getElem_reverse]; congr 1; wr_omega
        rw [h1, h2]
        let e1 : Fin T.m := ⟨Q₂.edges[k]'hk, by rw [hge]; exact hm⟩
        let e2 : Fin T.m := ⟨P₂.edges[k']'hk'_lt, hm⟩
        have hfin : e1 = e2 := Fin.ext hge
        change Joins (T.edge e1) _ _
        rw [hfin]
        exact hjoin.symm
      have hQ₂_prop : ∀ v ∈ Q₂.inner, v ∉ Ω := by
        intro v hv
        have hrev_in : Q₂.inner = P₂.inner.reverse := by
          unfold Q₂ Path.inner
          cases hvs : P₂.verts with
          | nil => simp
          | cons a tl =>
            cases tl with
            | nil => simp
            | cons b tl' =>
              have hne_b : b :: tl' ≠ [] := List.cons_ne_nil _ _
              have hlast := List.dropLast_append_getLast hne_b
              simp only [List.tail_cons]
              conv_lhs => rw [← hlast]
              simp [List.reverse_append]
        rw [hrev_in, List.mem_reverse] at hv
        exact hprop₂ v hv
      exact ⟨P₁, Q₂, ⟨hP₁, hprop₁⟩, ⟨hQ₂_in, hQ₂_prop⟩,
        fun v hv1 hv2 => hdisj v hv1 (by simpa [Q₂] using hv2),
        hne1, by rw [hQ₂_f, hQ₂_l]; exact hne2.symm, hf1, hl1,
        by rw [hQ₂_f]; exact hl2, by rw [hQ₂_l]; exact hf2,
        by rw [hQ₂_f]; exact h1, by rw [hQ₂_l]; exact h2⟩
  obtain ⟨Q₁, Q₂, ⟨hQ₁, hprop₁⟩, ⟨hQ₂, hprop₂⟩, hdisjQ, hne1, hne2, hf1, hl1, hf2, hl2, hcb1, hcb2⟩ := hord_ex
  -- Compute cyclic positions `i0, i1, i2, i3` of `Q₁.first, Q₂.first, Q₁.last, Q₂.last` in `Ω`,
  -- and cyclic distances `0 < d1 < d2 < d3 < L`.
  let L := Ω.length
  have hLpos : 0 < L := by wr_omega
  let i0 := Ω.idxOf Q₁.first
  let i1 := Ω.idxOf Q₂.first
  let i2 := Ω.idxOf Q₁.last
  let i3 := Ω.idxOf Q₂.last
  have hi0 : i0 < L := List.idxOf_lt_length_iff.mpr hf1
  have hi1 : i1 < L := List.idxOf_lt_length_iff.mpr hf2
  have hi2 : i2 < L := List.idxOf_lt_length_iff.mpr hl1
  have hi3 : i3 < L := List.idxOf_lt_length_iff.mpr hl2
  have hi02 : i0 ≠ i2 := fun h => hne1 (by
    have h1 := List.getElem_idxOf hi0; have h2 := List.getElem_idxOf hi2
    simp only [i0, i2] at h h1 h2; rw [← h1, ← h2]; congr 1)
  let d1 := (i1 + L - i0) % L
  let d2 := (i2 + L - i0) % L
  let d3 := (i3 + L - i0) % L
  have hd1_lt : 0 < d1 ∧ d1 < d2 := (cyclicBetween_iff_mod hi0 hi2 hi1 hi02).mp hcb1
  have hd2_lt : d2 < L := Nat.mod_lt _ hLpos
  have hd3_gt : d2 < d3 ∧ d3 < L := by
    have hmod := (cyclicBetween_iff_mod hi2 hi0 hi3 hi02.symm).mp hcb2
    have hd2_pos : 0 < d2 := by wr_omega
    have h02 : (i0 + L - i2) % L = L - d2 := by
      by_cases h : i0 ≤ i2
      · have hd2e : d2 = i2 - i0 := by
          dsimp [d2]
          rw [show i2 + L - i0 = (i2 - i0) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        rw [hd2e, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
      · have hd2e : d2 = i2 + L - i0 := Nat.mod_eq_of_lt (by wr_omega)
        rw [hd2e, show i0 + L - i2 = (i0 - i2) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]; wr_omega
    rw [h02] at hmod
    have hd3_ltL : d3 < L := Nat.mod_lt _ hLpos
    refine ⟨?_, hd3_ltL⟩
    have hi32 : i3 ≠ i2 := fun h => by
      rw [h, show i2 + L - i2 = L by wr_omega, Nat.mod_self] at hmod; wr_omega
    by_cases h02' : i0 < i2
    · have hd2v : d2 = i2 - i0 := by
        dsimp [d2]
        rw [show i2 + L - i0 = (i2 - i0) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      by_cases h23 : i2 < i3
      · have hd3v : d3 = i3 - i0 := by
          dsimp [d3]
          rw [show i3 + L - i0 = (i3 - i0) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
        wr_omega
      · by_cases h30 : i3 < i0
        · have hd3v : d3 = i3 + L - i0 := Nat.mod_eq_of_lt (by wr_omega)
          wr_omega
        · have hmod32 : (i3 + L - i2) % L = i3 + L - i2 := Nat.mod_eq_of_lt (by wr_omega)
          rw [hmod32] at hmod; wr_omega
    · have hd2v : d2 = i2 + L - i0 := Nat.mod_eq_of_lt (by wr_omega)
      by_cases h23 : i2 < i3
      · by_cases h30 : i3 < i0
        · have hd3v : d3 = i3 + L - i0 := Nat.mod_eq_of_lt (by wr_omega)
          wr_omega
        · have hmod32 : (i3 + L - i2) % L = i3 - i2 := by
            rw [show i3 + L - i2 = (i3 - i2) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
          rw [hmod32] at hmod; wr_omega
      · have hmod32 : (i3 + L - i2) % L = i3 + L - i2 := Nat.mod_eq_of_lt (by wr_omega)
        rw [hmod32] at hmod; wr_omega
  -- Helper: `(i0 + d_k) % L = i_k`
  have hadd_mod : ∀ a < L, (i0 + (a + L - i0) % L) % L = a := by
    intro a ha
    by_cases h : i0 ≤ a
    · have h1 : (a + L - i0) % L = a - i0 := by
        rw [show a + L - i0 = (a - i0) + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      rw [h1, show i0 + (a - i0) = a by wr_omega, Nat.mod_eq_of_lt ha]
    · have h1 : (a + L - i0) % L = a + L - i0 := Nat.mod_eq_of_lt (by wr_omega)
      rw [h1, show i0 + (a + L - i0) = a + L by wr_omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hpos_v : ∀ a (ha : a < L), Ω[(i0 + (a + L - i0) % L) % L]'(Nat.mod_lt _ hLpos) = Ω[a]'ha := fun a ha => by
    congr 1; exact hadd_mod a ha
  have hq1f_eq : Ω[i0 % L]'(Nat.mod_lt _ hLpos) = Q₁.first := by
    have hmod0 : i0 % L = i0 := Nat.mod_eq_of_lt hi0
    have hidx0 : Ω[i0 % L]'(Nat.mod_lt _ hLpos) = Ω[i0]'hi0 := by congr 1
    rw [hidx0]; exact List.getElem_idxOf hi0
  have hq2f_eq : Ω[(i0 + d1) % L]'(Nat.mod_lt _ hLpos) = Q₂.first := by
    rw [hpos_v i1 hi1]; exact List.getElem_idxOf hi1
  have hq1l_eq : Ω[(i0 + d2) % L]'(Nat.mod_lt _ hLpos) = Q₁.last := by
    rw [hpos_v i2 hi2]; exact List.getElem_idxOf hi2
  have hq2l_eq : Ω[(i0 + d3) % L]'(Nat.mod_lt _ hLpos) = Q₂.last := by
    rw [hpos_v i3 hi3]; exact List.getElem_idxOf hi3
  -- The 5 pairwise-disjoint connected branch sets of `K_5` in `F₀ = rimAugGraph T Ω`!
  let A1 := cycArc Ω i0 d1
  let A2 := cycArc Ω (i0 + d1) (d2 - d1)
  let A3 := cycArc Ω (i0 + d2) (d3 - d2)
  let A4 := cycArc Ω (i0 + d3) (L - d3)
  let B0 : List ℕ := [T.n]
  let B1 : List ℕ := A1 ++ Q₁.verts.dropLast
  let B2 : List ℕ := A2 ++ Q₂.verts.dropLast
  let B3 : List ℕ := A3
  let B4 : List ℕ := A4
  let Blist : List (List ℕ) := [B0, B1, B2, B3, B4]
  have hQ1_ge2 : 2 ≤ Q₁.verts.length := by
    by_contra hlt
    have h1 : Q₁.verts.length = 1 := by have := List.length_pos_of_ne_nil hQ₁.1; wr_omega
    cases hv : Q₁.verts with
    | nil => exact hQ₁.1 hv
    | cons a tl =>
      cases tl with
      | nil => exact hne1 (by simp [Path.first, Path.last, hv])
      | cons _ _ => simp [hv] at h1
  have hQ2_ge2 : 2 ≤ Q₂.verts.length := by
    by_contra hlt
    have h1 : Q₂.verts.length = 1 := by have := List.length_pos_of_ne_nil hQ₂.1; wr_omega
    cases hv : Q₂.verts with
    | nil => exact hQ₂.1 hv
    | cons a tl =>
      cases tl with
      | nil => exact hne2 (by simp [Path.first, Path.last, hv])
      | cons _ _ => simp [hv] at h1
  -- Key property of `Q.verts.dropLast`: every vertex is either `Q.first` or in `Q.inner` (hence `∉ Ω`).
  have hdl_mem_or_inner : ∀ {Q : Path}, 2 ≤ Q.verts.length → ∀ v ∈ Q.verts.dropLast,
      v = Q.first ∨ v ∈ Q.inner := by
    intro Q hge v hv
    cases hvs : Q.verts with
    | nil => simp [hvs] at hge
    | cons a tl =>
      cases tl with
      | nil => simp [hvs] at hge
      | cons b tl' =>
        rw [hvs, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hv
        rcases List.mem_cons.mp hv with rfl | htl
        · exact Or.inl (by simp [Path.first, hvs])
        · exact Or.inr (by simp [Path.inner, hvs, htl])
  have hQ1_f_dl : Q₁.first ∈ Q₁.verts.dropLast := by
    cases hvs : Q₁.verts with
    | nil => exact (hQ₁.1 hvs).elim
    | cons a tl =>
      cases tl with
      | nil => simp [hvs] at hQ1_ge2
      | cons b tl' => simp [Path.first, hvs]
  have hQ2_f_dl : Q₂.first ∈ Q₂.verts.dropLast := by
    cases hvs : Q₂.verts with
    | nil => exact (hQ₂.1 hvs).elim
    | cons a tl =>
      cases tl with
      | nil => simp [hvs] at hQ2_ge2
      | cons b tl' => simp [Path.first, hvs]
  -- Arcs partition `Ω` by cyclic offset `j ∈ [0, L)`
  have hA_off : ∀ {s len v : ℕ}, len ≤ L → v ∈ cycArc Ω s len →
      ∃ j < len, Ω[(s + j) % L]'(Nat.mod_lt _ hLpos) = v := fun _ hv =>
    (mem_cycArc_iff hLpos _ _ _).mp hv
  have hA_disj : ∀ {a1 l1 a2 l2 : ℕ}, a1 + l1 ≤ a2 → a2 + l2 ≤ L →
      ∀ v, v ∈ cycArc Ω (i0 + a1) l1 → v ∉ cycArc Ω (i0 + a2) l2 := by
    intro a1 l1 a2 l2 h12 h2L v hv1 hv2
    obtain ⟨j1, hj1, hEq1⟩ := (mem_cycArc_iff hLpos _ _ _).mp hv1
    obtain ⟨j2, hj2, hEq2⟩ := (mem_cycArc_iff hLpos _ _ _).mp hv2
    have hidx := (List.Nodup.getElem_inj_iff hS.2.1).mp (hEq1.trans hEq2.symm)
    have hmod_inj : ∀ x y, x < L → y < L → (i0 + x) % L = (i0 + y) % L → x = y := by
      intro x y hx hy h
      have hhi0 := hi0
      have hge_mod : ∀ z, z < L → ¬ i0 + z < L → (i0 + z) % L = i0 + z - L := fun z hz hge => by
        conv_lhs => rw [show i0 + z = (i0 + z - L) + L by wr_omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
      by_cases hx' : i0 + x < L <;> by_cases hy' : i0 + y < L
      · rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h; wr_omega
      · rw [Nat.mod_eq_of_lt hx', hge_mod y hy hy'] at h; wr_omega
      · rw [hge_mod x hx hx', Nat.mod_eq_of_lt hy'] at h; wr_omega
      · rw [hge_mod x hx hx', hge_mod y hy hy'] at h; wr_omega
    have hx := hmod_inj (a1 + j1) (a2 + j2) (by wr_omega) (by wr_omega)
      (by simpa [Nat.add_assoc] using hidx)
    wr_omega
  -- Helper: every pair of distinct `u, v < 5` has a joining edge in `rimAugGraph T Ω`!
  have hF0_m := rimAugGraph_m T Ω
  have hQ1_last_edge : ∃ e, ∃ hm : e < T.m, ∃ a ∈ Q₁.verts.dropLast, Joins (T.edge ⟨e, hm⟩) a Q₁.last := by
    have he_pos : 0 < Q₁.edges.length := by have := hQ₁.2.2.1; wr_omega
    let k := Q₁.edges.length - 1
    have hk : k < Q₁.edges.length := by wr_omega
    obtain ⟨hm, _, hj⟩ := hQ₁.2.2.2.2 ⟨k, hk⟩
    have hv1 : Q₁.verts.getD k 0 ∈ Q₁.verts.dropLast := by
      rw [List.getD_eq_getElem _ _ (by have := hQ₁.2.2.1; wr_omega)]
      have h := List.getElem_mem (l := Q₁.verts.dropLast) (n := k) (by simp; have := hQ₁.2.2.1; wr_omega)
      rwa [List.getElem_dropLast] at h
    have hv2 : Q₁.verts.getD (k + 1) 0 = Q₁.last := by
      have hlen := hQ₁.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hgl : ∀ (l : List ℕ) (d : ℕ) (h : l ≠ []), l.getLastD d = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; wr_omega) := by
        intro l; induction l with
        | nil => intro _ h; exact (h rfl).elim
        | cons a tl ih =>
          intro d _
          cases tl with
          | nil => rfl
          | cons b tl' =>
            rw [List.getLastD_cons]
            exact ih a (List.cons_ne_nil b tl')
      unfold Path.last; rw [hgl Q₁.verts 0 hQ₁.1]; congr 1; wr_omega
    rw [hv2] at hj
    exact ⟨Q₁.edges[k]'hk, hm, Q₁.verts.getD k 0, hv1, hj⟩
  have hQ2_last_edge : ∃ e, ∃ hm : e < T.m, ∃ a ∈ Q₂.verts.dropLast, Joins (T.edge ⟨e, hm⟩) a Q₂.last := by
    have he_pos : 0 < Q₂.edges.length := by have := hQ₂.2.2.1; wr_omega
    let k := Q₂.edges.length - 1
    have hk : k < Q₂.edges.length := by wr_omega
    obtain ⟨hm, _, hj⟩ := hQ₂.2.2.2.2 ⟨k, hk⟩
    have hv1 : Q₂.verts.getD k 0 ∈ Q₂.verts.dropLast := by
      rw [List.getD_eq_getElem _ _ (by have := hQ₂.2.2.1; wr_omega)]
      have h := List.getElem_mem (l := Q₂.verts.dropLast) (n := k) (by simp; have := hQ₂.2.2.1; wr_omega)
      rwa [List.getElem_dropLast] at h
    have hv2 : Q₂.verts.getD (k + 1) 0 = Q₂.last := by
      have hlen := hQ₂.2.2.1
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      have hgl : ∀ (l : List ℕ) (d : ℕ) (h : l ≠ []), l.getLastD d = l[l.length - 1]'(by have := List.length_pos_of_ne_nil h; wr_omega) := by
        intro l; induction l with
        | nil => intro _ h; exact (h rfl).elim
        | cons a tl ih =>
          intro d _
          cases tl with
          | nil => rfl
          | cons b tl' =>
            rw [List.getLastD_cons]
            exact ih a (List.cons_ne_nil b tl')
      unfold Path.last; rw [hgl Q₂.verts 0 hQ₂.1]; congr 1; wr_omega
    rw [hv2] at hj
    exact ⟨Q₂.edges[k]'hk, hm, Q₂.verts.getD k 0, hv1, hj⟩
  -- Witness edge in `rimAugGraph T Ω` for each pair `u < v < 5`
  have hedge_between : ∀ u v : ℕ, u < 5 → v < 5 → u < v →
      ∃ e, ∃ hm : e < (rimAugGraph T Ω).m, ∃ a ∈ Blist.getD u [], ∃ b ∈ Blist.getD v [],
        Joins ((rimAugGraph T Ω).edge ⟨e, hm⟩) a b := by
    intro u v hu hv huv
    have hq1_in_B1 : Q₁.first ∈ B1 := List.mem_append_left _ ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, hd1_lt.1, by simpa using hq1f_eq⟩)
    have hq2_in_B2 : Q₂.first ∈ B2 := List.mem_append_left _ ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq2f_eq⟩)
    have hq1l_in_B3 : Q₁.last ∈ B3 := (mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq1l_eq⟩
    have hq2l_in_B4 : Q₂.last ∈ B4 := (mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq2l_eq⟩
    interval_cases u <;> interval_cases v
    · -- 0-1: outer hub spoke to Q₁.first = Ω[i0]
      refine ⟨T.m + L + i0, by rw [hF0_m]; wr_omega, T.n, by simp [Blist, B0], Q₁.first, hq1_in_B1, ?_⟩
      rw [rimAugGraph_edge_hub hi0]; left; exact ⟨rfl, List.getElem_idxOf hi0⟩
    · -- 0-2: outer hub spoke to Q₂.first = Ω[i1]
      refine ⟨T.m + L + i1, by rw [hF0_m]; wr_omega, T.n, by simp [Blist, B0], Q₂.first, hq2_in_B2, ?_⟩
      rw [rimAugGraph_edge_hub hi1]; left; exact ⟨rfl, List.getElem_idxOf hi1⟩
    · -- 0-3: outer hub spoke to Q₁.last = Ω[i2]
      refine ⟨T.m + L + i2, by rw [hF0_m]; wr_omega, T.n, by simp [Blist, B0], Q₁.last, hq1l_in_B3, ?_⟩
      rw [rimAugGraph_edge_hub hi2]; left; exact ⟨rfl, List.getElem_idxOf hi2⟩
    · -- 0-4: outer hub spoke to Q₂.last = Ω[i3]
      refine ⟨T.m + L + i3, by rw [hF0_m]; wr_omega, T.n, by simp [Blist, B0], Q₂.last, hq2l_in_B4, ?_⟩
      rw [rimAugGraph_edge_hub hi3]; left; exact ⟨rfl, List.getElem_idxOf hi3⟩
    · -- 1-2: cycle edge from end of A1 to start of A2
      let idx := (i0 + (d1 - 1)) % L
      have hidx : idx < L := Nat.mod_lt _ hLpos
      have hnxt : (idx + 1) % L = (i0 + d1) % L := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
      refine ⟨T.m + idx, by rw [hF0_m]; wr_omega, Ω[idx]'hidx,
        List.mem_append_left _ ((mem_cycArc_iff hLpos _ _ _).mpr ⟨d1 - 1, by wr_omega, rfl⟩),
        Q₂.first, hq2_in_B2, ?_⟩
      rw [rimAugGraph_edge_flagged hidx]; left
      exact ⟨rfl, by dsimp only; rw [← hq2f_eq]; congr 1⟩
    · -- 1-3: last edge of Q₁
      obtain ⟨e, hm, a, ha, hj⟩ := hQ1_last_edge
      refine ⟨e, by rw [hF0_m]; wr_omega, a, List.mem_append_right _ ha, Q₁.last, hq1l_in_B3, ?_⟩
      rwa [rimAugGraph_edge_orig hm]
    · -- 1-4: cycle edge from end of A4 to start of A1
      let idx := (i0 + L - 1) % L
      have hidx : idx < L := Nat.mod_lt _ hLpos
      have hnxt : (idx + 1) % L = i0 % L := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0 + L - 1 + 1 = i0 + L by wr_omega, Nat.add_mod_right]
      have hidx_eq : (i0 + d3 + (L - d3 - 1)) % L = idx := by congr 1; wr_omega
      refine ⟨T.m + idx, by rw [hF0_m]; wr_omega, Q₁.first, hq1_in_B1, Ω[idx]'hidx,
        (mem_cycArc_iff hLpos _ _ _).mpr ⟨L - d3 - 1, by wr_omega, by congr 1⟩, ?_⟩
      rw [rimAugGraph_edge_flagged hidx]; right
      exact ⟨rfl, by dsimp only; rw [← hq1f_eq]; congr 1⟩
    · -- 2-3: cycle edge from end of A2 to start of A3
      let idx := (i0 + d1 + (d2 - d1 - 1)) % L
      have hidx : idx < L := Nat.mod_lt _ hLpos
      have hnxt : (idx + 1) % L = (i0 + d2) % L := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
      refine ⟨T.m + idx, by rw [hF0_m]; wr_omega, Ω[idx]'hidx,
        List.mem_append_left _ ((mem_cycArc_iff hLpos _ _ _).mpr ⟨d2 - d1 - 1, by wr_omega, rfl⟩),
        Q₁.last, hq1l_in_B3, ?_⟩
      rw [rimAugGraph_edge_flagged hidx]; left
      exact ⟨rfl, by dsimp only; rw [← hq1l_eq]; congr 1⟩
    · -- 2-4: last edge of Q₂
      obtain ⟨e, hm, a, ha, hj⟩ := hQ2_last_edge
      refine ⟨e, by rw [hF0_m]; wr_omega, a, List.mem_append_right _ ha, Q₂.last, hq2l_in_B4, ?_⟩
      rwa [rimAugGraph_edge_orig hm]
    · -- 3-4: cycle edge from end of A3 to start of A4
      let idx := (i0 + d2 + (d3 - d2 - 1)) % L
      have hidx : idx < L := Nat.mod_lt _ hLpos
      have hnxt : (idx + 1) % L = (i0 + d3) % L := by
        dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; wr_omega
      refine ⟨T.m + idx, by rw [hF0_m]; wr_omega, Ω[idx]'hidx,
        (mem_cycArc_iff hLpos _ _ _).mpr ⟨d3 - d2 - 1, by wr_omega, rfl⟩,
        Q₂.last, hq2l_in_B4, ?_⟩
      rw [rimAugGraph_edge_flagged hidx]; left
      exact ⟨rfl, by dsimp only; rw [← hq2l_eq]; congr 1⟩
  -- Build the `MinorModel` for `completeGraph 5` in `rimAugGraph T Ω`!
  have hK5_lt : ∀ j : Fin (completeGraph 5).m,
      ((completeGraph 5).edge j).1 < 5 ∧ ((completeGraph 5).edge j).2 < 5 ∧
      ((completeGraph 5).edge j).1 ≠ ((completeGraph 5).edge j).2 := fun j =>
    ⟨(completeGraph_isSimple 5).1 _ (List.getElem_mem j.2) |>.1,
     (completeGraph_isSimple 5).1 _ (List.getElem_mem j.2) |>.2,
     (completeGraph_isSimple 5).2.1 _ (List.getElem_mem j.2)⟩
  have hedge_any : ∀ j : Fin (completeGraph 5).m,
      ∃ e, ∃ hm : e < (rimAugGraph T Ω).m,
        ∃ a ∈ Blist.getD ((completeGraph 5).edge j).1 [],
        ∃ b ∈ Blist.getD ((completeGraph 5).edge j).2 [],
          Joins ((rimAugGraph T Ω).edge ⟨e, hm⟩) a b := fun j => by
    obtain ⟨h1, h2, hne⟩ := hK5_lt j
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hedge_between _ _ h1 h2 hlt
    · obtain ⟨e, hm, b, hb, a, ha, hj⟩ := hedge_between _ _ h2 h1 hgt
      exact ⟨e, hm, a, ha, b, hb, hj.symm⟩
  let M : MinorModel :=
    ⟨Blist, List.ofFn fun j : Fin (completeGraph 5).m => (hedge_any j).choose⟩
  refine ⟨M, rfl, by simp [M], ?_, ?_, ?_, ?_⟩
  · -- Branch sets `< (rimAugGraph T Ω).n = T.n + 1`
    intro v hv u hu
    have hv5 : v < 5 := hv
    have hA_lt : ∀ s len x, x ∈ cycArc Ω s len → x < T.n := fun s len x hx => by
      obtain ⟨j, _, rfl⟩ := (mem_cycArc_iff hLpos s len x).mp hx
      exact hS.2.2 _ (List.getElem_mem _)
    simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M] at hu
    interval_cases v
    · simp only [Blist, B0, List.getD_cons_zero, List.mem_singleton] at hu
      rw [hu, rimAugGraph_n]; wr_omega
    · simp only [Blist, B1, List.getD_cons_succ, List.getD_cons_zero, List.mem_append] at hu
      rcases hu with h | h
      · rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hA_lt _ _ _ h)
      · rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hQ₁.2.2.2.1 u (List.dropLast_subset _ h))
    · simp only [Blist, B2, List.getD_cons_succ, List.getD_cons_zero, List.mem_append] at hu
      rcases hu with h | h
      · rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hA_lt _ _ _ h)
      · rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hQ₂.2.2.2.1 u (List.dropLast_subset _ h))
    · simp only [Blist, B3, List.getD_cons_succ, List.getD_cons_zero] at hu
      rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hA_lt _ _ _ hu)
    · simp only [Blist, B4, List.getD_cons_succ, List.getD_cons_zero] at hu
      rw [rimAugGraph_n]; exact Nat.lt_succ_of_lt (hA_lt _ _ _ hu)
  · -- Connectedness of each branch set
    have hΩ_nd : Ω.Nodup := hS.2.1
    have hL_eq : L = Ω.length := rfl
    intro v hv
    have hv5 : v < 5 := hv
    interval_cases v
    · have hset : M.branchSet 0 = {T.n} := by ext x; simp [MinorModel.branchSet, M, Blist, B0]
      rw [hset]; exact { nonempty := ⟨⟨T.n, rfl⟩⟩, preconnected := fun a b => by rw [Subtype.ext (a.2.trans b.2.symm)] }
    · have hset : M.branchSet 1 = {x | x ∈ A1} ∪ {x | x ∈ Q₁.verts.dropLast} := by
        ext x; simp [MinorModel.branchSet, M, Blist, B1]
      rw [hset]
      exact connectedSet_union_of_inter
        (cycArc_connected_rimAug hΩ_nd hΩ4 hd1_lt.1 (by wr_omega))
        (path_dropLast_connected_rimAug hQ₁ hQ1_ge2)
        ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, hd1_lt.1, by simpa using hq1f_eq⟩)
        hQ1_f_dl
    · have hset : M.branchSet 2 = {x | x ∈ A2} ∪ {x | x ∈ Q₂.verts.dropLast} := by
        ext x; simp [MinorModel.branchSet, M, Blist, B2]
      rw [hset]
      exact connectedSet_union_of_inter
        (cycArc_connected_rimAug hΩ_nd hΩ4 (by wr_omega) (by wr_omega))
        (path_dropLast_connected_rimAug hQ₂ hQ2_ge2)
        ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq2f_eq⟩)
        hQ2_f_dl
    · have hset : M.branchSet 3 = {x | x ∈ A3} := by ext x; simp [MinorModel.branchSet, M, Blist, B3]
      rw [hset]; exact cycArc_connected_rimAug hΩ_nd hΩ4 (by wr_omega) (by wr_omega)
    · have hset : M.branchSet 4 = {x | x ∈ A4} := by ext x; simp [MinorModel.branchSet, M, Blist, B4]
      rw [hset]; exact cycArc_connected_rimAug hΩ_nd hΩ4 (by wr_omega) (by wr_omega)
  · -- Pairwise disjointness of the 5 branch sets
    have hL_eq : L = Ω.length := rfl
    have hA_mem_Ω : ∀ s len x, x ∈ cycArc Ω s len → x ∈ Ω := fun s len x hx => by
      obtain ⟨j, _, rfl⟩ := (mem_cycArc_iff hLpos s len x).mp hx; exact List.getElem_mem _
    have hA_lt : ∀ s len x, x ∈ cycArc Ω s len → x < T.n := fun s len x hx =>
      hS.2.2 x (hA_mem_Ω s len x hx)
    have hQ1_not_arc : ∀ a len, 0 < a → a + len ≤ L → ∀ x ∈ Q₁.verts.dropLast, x ∉ cycArc Ω (i0 + a) len := by
      intro a len ha hlen x hx hxa
      rcases hdl_mem_or_inner hQ1_ge2 x hx with rfl | hin
      · exact hA_disj (a1 := 0) (l1 := 1) (a2 := a) (l2 := len) (by wr_omega) hlen Q₁.first
          ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq1f_eq⟩) hxa
      · exact hprop₁ x hin (hA_mem_Ω _ _ x hxa)
    have hQ2_not_arc : ∀ a len, (a + len ≤ d1 ∨ d2 ≤ a) → a + len ≤ L →
        ∀ x ∈ Q₂.verts.dropLast, x ∉ cycArc Ω (i0 + a) len := by
      intro a len hdisj' hlen x hx hxa
      rcases hdl_mem_or_inner hQ2_ge2 x hx with rfl | hin
      · rcases hdisj' with hlo | hhi
        · exact hA_disj (a1 := a) (l1 := len) (a2 := d1) (l2 := d2 - d1) hlo (by wr_omega) Q₂.first
            hxa ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq2f_eq⟩)
        · exact hA_disj (a1 := d1) (l1 := d2 - d1) (a2 := a) (l2 := len) (by wr_omega) hlen Q₂.first
            ((mem_cycArc_iff hLpos _ _ _).mpr ⟨0, by wr_omega, by simpa using hq2f_eq⟩) hxa
      · exact hprop₂ x hin (hA_mem_Ω _ _ x hxa)
    have hA1_eq : A1 = cycArc Ω (i0 + 0) d1 := by simp [A1]
    have hdisj_lt : ∀ u v : ℕ, u < 5 → v < 5 → u < v → Disjoint (M.branchSet u) (M.branchSet v) := by
      intro u v hu hv huv
      rw [Set.disjoint_left]; intro x hxu hxv
      simp only [MinorModel.branchSet, Set.mem_ofPred_eq, M] at hxu hxv
      interval_cases u <;> interval_cases v
      · -- 0 vs 1
        simp only [Blist, B0, B1, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton, List.mem_append] at hxu hxv
        subst hxu; rcases hxv with h | h
        · exact absurd (hA_lt _ _ _ h) (by wr_omega)
        · exact Nat.lt_irrefl T.n (hQ₁.2.2.2.1 T.n (List.dropLast_subset _ h))
      · -- 0 vs 2
        simp only [Blist, B0, B2, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton, List.mem_append] at hxu hxv
        subst hxu; rcases hxv with h | h
        · exact absurd (hA_lt _ _ _ h) (by wr_omega)
        · exact Nat.lt_irrefl T.n (hQ₂.2.2.2.1 T.n (List.dropLast_subset _ h))
      · -- 0 vs 3
        simp only [Blist, B0, B3, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at hxu hxv
        subst hxu; exact absurd (hA_lt _ _ _ hxv) (by wr_omega)
      · -- 0 vs 4
        simp only [Blist, B0, B4, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at hxu hxv
        subst hxu; exact absurd (hA_lt _ _ _ hxv) (by wr_omega)
      · -- 1 vs 2
        simp only [Blist, B1, B2, List.getD_cons_zero, List.getD_cons_succ, List.mem_append] at hxu hxv
        rcases hxu with h1 | h1 <;> rcases hxv with h2 | h2
        · exact hA_disj (a1 := 0) (l1 := d1) (a2 := d1) (l2 := d2 - d1) (by wr_omega) (by wr_omega) x (hA1_eq ▸ h1) h2
        · exact hQ2_not_arc 0 d1 (Or.inl (by wr_omega)) (by wr_omega) x h2 (hA1_eq ▸ h1)
        · exact hQ1_not_arc d1 (d2 - d1) hd1_lt.1 (by wr_omega) x h1 h2
        · exact hdisjQ x (List.dropLast_subset _ h1) (List.dropLast_subset _ h2)
      · -- 1 vs 3
        simp only [Blist, B1, B3, List.getD_cons_zero, List.getD_cons_succ, List.mem_append] at hxu hxv
        rcases hxu with h1 | h1
        · exact hA_disj (a1 := 0) (l1 := d1) (a2 := d2) (l2 := d3 - d2) (by wr_omega) (by wr_omega) x (hA1_eq ▸ h1) hxv
        · exact hQ1_not_arc d2 (d3 - d2) (by wr_omega) (by wr_omega) x h1 hxv
      · -- 1 vs 4
        simp only [Blist, B1, B4, List.getD_cons_zero, List.getD_cons_succ, List.mem_append] at hxu hxv
        rcases hxu with h1 | h1
        · exact hA_disj (a1 := 0) (l1 := d1) (a2 := d3) (l2 := L - d3) (by wr_omega) (by wr_omega) x (hA1_eq ▸ h1) hxv
        · exact hQ1_not_arc d3 (L - d3) (by wr_omega) (by wr_omega) x h1 hxv
      · -- 2 vs 3
        simp only [Blist, B2, B3, List.getD_cons_zero, List.getD_cons_succ, List.mem_append] at hxu hxv
        rcases hxu with h1 | h1
        · exact hA_disj (a1 := d1) (l1 := d2 - d1) (a2 := d2) (l2 := d3 - d2) (by wr_omega) (by wr_omega) x h1 hxv
        · exact hQ2_not_arc d2 (d3 - d2) (Or.inr (by wr_omega)) (by wr_omega) x h1 hxv
      · -- 2 vs 4
        simp only [Blist, B2, B4, List.getD_cons_zero, List.getD_cons_succ, List.mem_append] at hxu hxv
        rcases hxu with h1 | h1
        · exact hA_disj (a1 := d1) (l1 := d2 - d1) (a2 := d3) (l2 := L - d3) (by wr_omega) (by wr_omega) x h1 hxv
        · exact hQ2_not_arc d3 (L - d3) (Or.inr (by wr_omega)) (by wr_omega) x h1 hxv
      · -- 3 vs 4
        simp only [Blist, B3, B4, List.getD_cons_zero, List.getD_cons_succ] at hxu hxv
        exact hA_disj (a1 := d2) (l1 := d3 - d2) (a2 := d3) (l2 := L - d3) (by wr_omega) (by wr_omega) x hxu hxv
    intro u hu v hv hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj_lt u v hu hv hlt
    · exact (hdisj_lt v u hv hu hgt).symm
  · -- Edge realization
    intro j
    have hge : M.edge.getD j.1 0 = (hedge_any j).choose := by
      simp only [M]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    obtain ⟨hm, a, ha, b, hb, hj⟩ := (hedge_any j).choose_spec
    refine ⟨by rw [hge]; exact hm, a, ha, b, hb, ?_⟩
    have hfin : (⟨M.edge.getD j.1 0, by rw [hge]; exact hm⟩ : Fin (rimAugGraph T Ω).m) =
        ⟨(hedge_any j).choose, hm⟩ := Fin.ext hge
    rw [hfin]; exact hj

end

/-! ## Section 3: Small-boundary bag-order bound from component replacement + 4-linked torso -/

/-- Star tree decomposition with center bag `D0` (node `0`) and leaf bags `leaves[0], …, leaves[r-1]`
(nodes `1, …, r`), each joined to node `0`. -/
private noncomputable def starTD (D0 : Finset ℕ) (leaves : List (Finset ℕ)) : TreeDecomp where
  bags := (D0 :: leaves).map Finset.toList
  treeEdges := (List.range leaves.length).map fun i => (0, i + 1)

private lemma starTD_k (D0 : Finset ℕ) (leaves : List (Finset ℕ)) :
    (starTD D0 leaves).k = leaves.length + 1 := by
  simp [starTD, TreeDecomp.k]

private lemma starTD_bag_zero (D0 : Finset ℕ) (leaves : List (Finset ℕ)) :
    (starTD D0 leaves).bag 0 = D0 := by
  simp [starTD, TreeDecomp.bag]

private lemma starTD_bag_succ (D0 : Finset ℕ) (leaves : List (Finset ℕ)) {i : ℕ} (hi : i < leaves.length) :
    (starTD D0 leaves).bag (i + 1) = leaves[i]'hi := by
  simp only [starTD, TreeDecomp.bag, List.map_cons, List.getD_cons_succ]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  ext x; simp

private lemma starTD_tree_adj (D0 : Finset ℕ) (leaves : List (Finset ℕ))
    (a b : Fin (starTD D0 leaves).k) :
    (starTD D0 leaves).tree.Adj a b ↔ (a.1 = 0 ∧ 0 < b.1) ∨ (b.1 = 0 ∧ 0 < a.1) := by
  have hk := starTD_k D0 leaves
  simp only [TreeDecomp.tree, starTD, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, _, ⟨i, hi, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; exact ⟨h1.symm, by wr_omega⟩
    · right; exact ⟨h1.symm, by wr_omega⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · have hblt := b.2
      refine ⟨fun h => by have := congrArg Fin.val h; wr_omega,
        (0, b.1), ⟨b.1 - 1, by wr_omega, by congr 1; wr_omega⟩, Or.inl ⟨ha.symm, rfl⟩⟩
    · have halt := a.2
      refine ⟨fun h => by have := congrArg Fin.val h; wr_omega,
        (0, a.1), ⟨a.1 - 1, by wr_omega, by congr 1; wr_omega⟩, Or.inr ⟨hb.symm, rfl⟩⟩

private lemma starTD_isTree (D0 : Finset ℕ) (leaves : List (Finset ℕ)) :
    (starTD D0 leaves).tree.IsTree := by
  have hk := starTD_k D0 leaves
  let z0 : Fin (starTD D0 leaves).k := ⟨0, by wr_omega⟩
  have hconn : (starTD D0 leaves).tree.Connected := by
    refine { nonempty := ⟨z0⟩, preconnected := fun a b => ?_ }
    have hto : ∀ x : Fin (starTD D0 leaves).k, (starTD D0 leaves).tree.Reachable z0 x := fun x => by
      by_cases hx : x.1 = 0
      · rw [show x = z0 from Fin.ext hx]
      · exact SimpleGraph.Adj.reachable ((starTD_tree_adj D0 leaves z0 x).mpr (Or.inl ⟨rfl, by wr_omega⟩))
    exact (hto a).symm.trans (hto b)
  refine ⟨hconn, ?_⟩
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ b _ hab rest =>
    cases rest with
    | nil => simp at hlen
    | @cons _ c _ hbc rest2 =>
      cases rest2 with
      | nil => simp at hlen
      | @cons _ d _ hcd rest3 =>
        have h1 := (starTD_tree_adj D0 leaves u b).mp hab
        have h2 := (starTD_tree_adj D0 leaves b c).mp hbc
        have h3 := (starTD_tree_adj D0 leaves c d).mp hcd
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
        rcases h1 with ⟨ha0, hbpos⟩ | ⟨hb0, hapos⟩
        · have hc0 : c.1 = 0 := by rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
          have hdpos : 0 < d.1 := by rcases h3 with ⟨_, h⟩ | ⟨h, _⟩ <;> wr_omega
          have hac : c = u := Fin.ext (hc0.trans ha0.symm)
          have hc_in : c ∈ rest3.support := hac ▸ rest3.end_mem_support
          have hnd2 := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          cases rest3 with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc_in
            exact absurd (hc_in ▸ hc0) (by wr_omega)
          | cons _ rest4 =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_in
            rcases hc_in with hcd' | hc4
            · exact absurd (hcd' ▸ hc0) (by wr_omega)
            · exact hnd2 (List.mem_cons_of_mem d hc4)
        · have hcpos : 0 < c.1 := by rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> wr_omega
          have hd0 : d.1 = 0 := by rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
          have hbd : b = d := Fin.ext (hb0.trans hd0.symm)
          have hnd1 := (List.nodup_cons.mp hnodup).1
          exact hnd1 (by rw [hbd]; simp)

public section

/-- **Lemma 8.1 small-boundary bag bound:**
Given a reduced graph `J` of `(G, Ω)` at parameter `k = 2 * d + 2` (replacement order `≤ M`), a
4-linked bag `B` of `J` relabeled by `σ` so `B' = Finset.range T.n`, and a clique torso `T` on
`B'` (`T.adj = J_σ.torso B'`), every `U ⊆ V(T) \ Ω_T` with `|N_T(U)| ≤ 2 * d + 1` satisfies
`SmallBoundaryBagBound T Ω_T d (3 * (2 * k - 2 + M))`. -/
theorem smallBoundaryBagBound_of_compaction_torso
    {G J T : Graph} {Ω_G Ω_T : List ℕ} {d M : ℕ}
    (W : CompactionWitness G Ω_G.toFinset (2 * d + 2) M J)
    {σ σ_inv : ℕ → ℕ} (hσ : IsVertPerm J.n σ σ_inv)
    (hΩ_T : Ω_T = (Ω_G.map W.embR).map σ)
    (hJ_σ_B : IsLinkedBag (relabelGraph σ J) Ω_T.toFinset (Finset.range T.n) 4)
    (hTn_le : T.n ≤ J.n)
    (hT_adj : T.adj = (relabelGraph σ J).torso (Finset.range T.n)) :
    SmallBoundaryBagBound T Ω_T d (3 * (2 * (2 * d + 2) - 2 + M)) := by
  classical
  let k := 2 * d + 2
  let Jσ := relabelGraph σ J
  have hJσ : Jσ.IsValid := relabelGraph_isValid W.J_valid hσ.1
  let B' := Finset.range T.n
  let Rσ : Finset ℕ := (Finset.range W.C_R.n).image σ
  -- Step 0: Linkage on `Rσ` in `Jσ` (from `W.hLinks` relabeled by `σ`)
  have hLinks_σ : ∀ X : Finset ℕ, X ⊆ Rσ → X.card ≤ k →
      Jσ.HasDisjointPaths X Ω_T.toFinset X.card := by
    intro X hX hXk
    let X₀ : Finset ℕ := X.image σ_inv
    have hX₀_sub : X₀ ⊆ Finset.range W.C_R.n := by
      intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hX hy)
      have hr_lt : r < J.n := W.A_new.ctx_lt r hr
      rwa [hσ.2.2.1 r hr_lt]
    have hX₀_card : X₀.card = X.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hEq => ?_
      have ha_lt : a < J.n := by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hX ha); exact hσ.1 r (W.A_new.ctx_lt r hr)
      have hb_lt : b < J.n := by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hX hb); exact hσ.1 r (W.A_new.ctx_lt r hr)
      exact hσ.symm.injOn ha_lt hb_lt hEq
    have hΩ_eq : Ω_T.toFinset = (Ω_G.toFinset.image W.embR).image σ := by
      rw [hΩ_T]; ext v; simp
    obtain ⟨paths, hdisj⟩ := W.hLinks X₀ hX₀_sub (hX₀_card ▸ hXk)
    -- Map each `XYPath` in `J` by `σ` into `Jσ`
    have hmap_walk : ∀ {a b : ℕ} (w : J.adj.Walk a b), a < J.n →
        ∃ w' : Jσ.adj.Walk (σ a) (σ b), (w'.IsPath ↔ w.IsPath) ∧ w'.support = w.support.map σ := by
      intro a b w ha
      induction w with
      | @nil x => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons x y c hxy rest ih =>
        have hy : y < J.n := (W.J_valid.adj_lt hxy).2
        obtain ⟨w', _, hsupp⟩ := ih hy
        have hxy' : Jσ.adj.Adj (σ x) (σ y) := (relabelGraph_adj_iff W.J_valid hσ ha hy).mpr hxy
        refine ⟨SimpleGraph.Walk.cons hxy' w', ?_⟩
        constructor
        · simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, hsupp]
          constructor
          · intro hnd
            rw [← List.map_cons] at hnd
            exact List.Nodup.of_map σ hnd
          · intro hnd
            rw [← List.map_cons]
            refine List.Nodup.map_on ?_ hnd
            intro u hu v hv hEq
            have hu_lt : u < J.n := by
              have hcon := (walk_support_connected_aux W.J_valid (SimpleGraph.Walk.cons hxy rest) ha).1
              exact hcon u (List.mem_toFinset.mpr hu)
            have hv_lt : v < J.n := by
              have hcon := (walk_support_connected_aux W.J_valid (SimpleGraph.Walk.cons hxy rest) ha).1
              exact hcon v (List.mem_toFinset.mpr hv)
            exact hσ.injOn hu_lt hv_lt hEq
        · simp [hsupp]
    have hex_p : ∀ i : Fin X₀.card, ∃ p : Jσ.XYPath X Ω_T.toFinset,
        p.walk.support = (paths i).walk.support.map σ := by
      intro i
      have hs_lt : (paths i).start < J.n := W.A_new.ctx_lt _ (hX₀_sub (paths i).start_mem)
      obtain ⟨w', hpath_iff, hsupp⟩ := hmap_walk (paths i).walk hs_lt
      have hs_X : σ (paths i).start ∈ X := by
        obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp (paths i).start_mem
        have hy_lt : y < J.n := by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hX hy); exact hσ.1 r (W.A_new.ctx_lt r hr)
        rw [← hEq, hσ.2.2.2 y hy_lt]; exact hy
      have hf_Ω : σ (paths i).finish ∈ Ω_T.toFinset := by
        rw [hΩ_eq]; exact Finset.mem_image_of_mem σ (paths i).finish_mem
      exact ⟨⟨σ (paths i).start, σ (paths i).finish, hs_X, hf_Ω, w',
        hpath_iff.mpr (paths i).isPath⟩, hsupp⟩
    choose Q hQ_supp using hex_p
    refine ⟨fun i => Q ⟨i.1, hX₀_card.symm ▸ i.2⟩, fun i j hij v hvi hvj => ?_⟩
    rw [hQ_supp, List.mem_map] at hvi hvj
    obtain ⟨u1, hu1, rfl⟩ := hvi
    obtain ⟨u2, hu2, hEq⟩ := hvj
    have hu1_lt : u1 < J.n := (walk_support_connected_aux W.J_valid (paths _).walk
      (W.A_new.ctx_lt _ (hX₀_sub (paths _).start_mem))).1 u1 (List.mem_toFinset.mpr hu1)
    have hu2_lt : u2 < J.n := (walk_support_connected_aux W.J_valid (paths _).walk
      (W.A_new.ctx_lt _ (hX₀_sub (paths _).start_mem))).1 u2 (List.mem_toFinset.mpr hu2)
    have h12 := hσ.injOn hu2_lt hu1_lt hEq
    exact hdisj ⟨i.1, hX₀_card.symm ▸ i.2⟩ ⟨j.1, hX₀_card.symm ▸ j.2⟩
      (fun h => hij (Fin.ext (Fin.mk.inj h))) u1 hu1 (h12 ▸ hu2)
  -- Main proof of `SmallBoundaryBagBound`
  intro U hU_sub S hS_card
  by_cases hUS_empty : U ∪ S = ∅
  · have hS0 : S = ∅ := Finset.subset_empty.mp (hUS_empty ▸ Finset.subset_union_right)
    have hE_nil : TreeDecomp.edgesIn T ∅ ++ rimCliqueEdges S = [] := by
      rw [hS0]; simp [TreeDecomp.edgesIn, rimCliqueEdges]
    refine ⟨TreeDecomp.empty, ?_, fun _ => by simp⟩
    rw [hUS_empty]; exact TreeDecomp.empty_isTreeDecompositionOn hE_nil
  have hU_in_B' : U ⊆ B' := fun u hu => (Finset.mem_sdiff.mp (hU_sub hu)).1
  have hU_disj_Ω : Disjoint U Ω_T.toFinset :=
    Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hU_sub hu)).2
  have hS_in_B' : S ⊆ B' := fun s hs => Finset.mem_range.mpr (Graph.mem_openNbr.mp hs).1
  -- Lift `U` to `U' ⊆ V(Jσ)`: `U` plus every `x ∈ V(Jσ) \ B'` whose `Jσ - B'` component meets `U`.
  let U' : Finset ℕ :=
    U ∪ (Finset.range Jσ.n).filter fun x =>
      x ∉ B' ∧ ∃ u ∈ U, u ∈ omittedCompNbrs Jσ B' x
  have hU'_disj_Ω : Disjoint U' Ω_T.toFinset := by
    rw [Finset.disjoint_left]; intro x hx hxΩ
    rcases Finset.mem_union.mp hx with hxU | hxF
    · exact Finset.disjoint_left.mp hU_disj_Ω hxU hxΩ
    · exact (Finset.mem_filter.mp hxF).2.1 (hJ_σ_B.1 hxΩ)
  -- Claim A: `Jσ.openNbr U' ⊆ S`
  have hNbr_sub : Jσ.openNbr U' ⊆ S := by
    intro y hy
    obtain ⟨hy_lt, hy_notU', x, hxU', hxy⟩ := Graph.mem_openNbr.mp hy
    have hyB' : y ∈ B' := by
      by_contra hy_notB'
      apply hy_notU'
      apply Finset.mem_union_right
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hy_lt, hy_notB', ?_⟩
      rcases Finset.mem_union.mp hxU' with hxU | hxF
      · refine ⟨x, hxU, ?_⟩
        rw [mem_omittedCompNbrs_iff ⟨hy_lt, hy_notB'⟩]
        exact ⟨hU_in_B' hxU, y, ⟨hy_lt, hy_notB'⟩, SimpleGraph.Reachable.refl _, Jσ.adj.adj_symm hxy⟩
      · obtain ⟨hx_rng, hx_notB', u, huU, hu_nbr⟩ := Finset.mem_filter.mp hxF
        have hx_lt : x < Jσ.n := Finset.mem_range.mp hx_rng
        rw [mem_omittedCompNbrs_iff ⟨hx_lt, hx_notB'⟩] at hu_nbr
        obtain ⟨huB', w, hw, hreach, hwu⟩ := hu_nbr
        refine ⟨u, huU, ?_⟩
        rw [mem_omittedCompNbrs_iff ⟨hy_lt, hy_notB'⟩]
        have hstep : (Jσ.adj.induce {v | v < Jσ.n ∧ v ∉ B'}).Adj ⟨y, hy_lt, hy_notB'⟩ ⟨x, hx_lt, hx_notB'⟩ :=
          Jσ.adj.adj_symm hxy
        exact ⟨huB', w, hw, hstep.reachable.trans hreach, hwu⟩
    have hy_notU : y ∉ U := fun h => hy_notU' (Finset.mem_union_left _ h)
    rw [Graph.mem_openNbr]
    refine ⟨Finset.mem_range.mp hyB', hy_notU, ?_⟩
    rcases Finset.mem_union.mp hxU' with hxU | hxF
    · refine ⟨x, hxU, ?_⟩
      rw [hT_adj]
      exact Graph.torso_adj_iff.mpr ⟨hxy.ne, hU_in_B' hxU, hyB', Or.inl hxy⟩
    · obtain ⟨hx_rng, hx_notB', u, huU, hu_nbr⟩ := Finset.mem_filter.mp hxF
      have hx_lt : x < Jσ.n := Finset.mem_range.mp hx_rng
      have huy_ne : u ≠ y := fun h => hy_notU (h ▸ huU)
      refine ⟨u, huU, ?_⟩
      rw [hT_adj, Graph.torso_adj_iff]
      refine ⟨huy_ne, hU_in_B' huU, hyB', Or.inr ⟨x, ⟨hx_lt, hx_notB'⟩, ?_, ?_⟩⟩
      · rw [Graph.mem_compOffNbr_iff]
        rw [mem_omittedCompNbrs_iff ⟨hx_lt, hx_notB'⟩] at hu_nbr
        obtain ⟨huB', w, hw, hr, hadj⟩ := hu_nbr
        exact ⟨huB', w, Graph.mem_compOff_iff.mpr ⟨hw, hr⟩, hadj⟩
      · rw [Graph.mem_compOffNbr_iff]
        exact ⟨hyB', x, Graph.self_mem_compOff ⟨hx_lt, hx_notB'⟩, hxy⟩
  -- Claim B: `(U' ∩ Rσ).card ≤ S.card`
  have hUR_le : (U' ∩ Rσ).card ≤ S.card := by
    by_contra hgt
    have hle : S.card + 1 ≤ (U' ∩ Rσ).card := by wr_omega
    obtain ⟨X, hX_sub, hX_card⟩ := Finset.exists_subset_card_eq hle
    have hX_Rσ : X ⊆ Rσ := Finset.Subset.trans hX_sub Finset.inter_subset_right
    have hX_U' : X ⊆ U' := Finset.Subset.trans hX_sub Finset.inter_subset_left
    obtain ⟨paths, hdisj⟩ := hLinks_σ X hX_Rσ (by wr_omega)
    -- Every path starts in `U'` and ends in `Ω_T` (outside `U'`), so it hits `Jσ.openNbr U' ⊆ S`!
    have hhit : ∀ i : Fin X.card, ∃ s ∈ S, s ∈ (paths i).walk.support := by
      intro i
      have hstep : ∀ {a b : ℕ} (w : Jσ.adj.Walk a b), a ∈ U' → b ∉ U' →
          ∃ s ∈ Jσ.openNbr U', s ∈ w.support := by
        intro a b w ha hb
        induction w with
        | nil => exact (hb ha).elim
        | @cons x y c hxy rest ih =>
          by_cases hy : y ∈ U'
          · obtain ⟨s, hs, hmem⟩ := ih hy hb
            exact ⟨s, hs, List.mem_cons_of_mem x hmem⟩
          · exact ⟨y, Graph.mem_openNbr.mpr ⟨(hJσ.adj_lt hxy).2, hy, x, ha, hxy⟩,
              List.mem_cons_of_mem x rest.start_mem_support⟩
      have ha : (paths i).start ∈ U' := hX_U' (paths i).start_mem
      have hb : (paths i).finish ∉ U' := fun h =>
        Finset.disjoint_left.mp hU'_disj_Ω h (paths i).finish_mem
      obtain ⟨s, hs, hmem⟩ := hstep (paths i).walk ha hb
      exact ⟨s, hNbr_sub hs, hmem⟩
    choose f hfS hfmem using hhit
    have hfinj : Set.InjOn f (Finset.univ : Finset (Fin X.card)) := fun i _ j _ hEq => by
      by_contra hne
      exact hdisj i j hne (f i) (hfmem i) (hEq ▸ hfmem j)
    have hcard := Finset.card_le_card_of_injOn f (fun i _ => hfS i) hfinj
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    wr_omega
  -- Claim C: Build star TD on `Jσ[U' ∪ S]` with center `D₀ = S ∪ (U' ∩ Rσ)` and one leaf per piece
  -- `c < W.numC`, then project every `x ∈ U' ∪ S` via `proj x = if x ∈ B' then {x} else omittedCompNbrs Jσ B' x`.
  let D₀ : Finset ℕ := S ∪ (U' ∩ Rσ)
  have hD0_card : D₀.card ≤ 2 * k - 2 := by
    have h1 : D₀.card ≤ S.card + (U' ∩ Rσ).card := Finset.card_union_le S (U' ∩ Rσ)
    dsimp only [k]; wr_omega
  let proj : ℕ → Finset ℕ := fun x => if x ∈ B' then {x} else omittedCompNbrs Jσ B' x
  have hproj_card : ∀ x ∈ U' ∪ S, (proj x).card ≤ 3 := by
    intro x hx
    dsimp only [proj]
    split_ifs with hxB
    · simp
    · have hx_lt : x < Jσ.n := by
        rcases Finset.mem_union.mp hx with hxU' | hxS
        · rcases Finset.mem_union.mp hxU' with hxU | hxF
          · exact absurd (hU_in_B' hxU) hxB
          · exact (Finset.mem_filter.mp hxF).1 |> Finset.mem_range.mp
        · exact absurd (hS_in_B' hxS) hxB
      have hlt4 : (omittedCompNbrs Jσ B' x).card < 4 := hJ_σ_B.2.2.1 x hx_lt hxB
      wr_omega
  have hproj_sub : ∀ x ∈ U' ∪ S, proj x ⊆ U ∪ S := by
    intro x hx
    dsimp only [proj]
    split_ifs with hxB
    · intro y hy; rw [Finset.mem_singleton.mp hy]
      rcases Finset.mem_union.mp hx with hxU' | hxS
      · rcases Finset.mem_union.mp hxU' with hxU | hxF
        · exact Finset.mem_union_left S hxU
        · exact absurd hxB (Finset.mem_filter.mp hxF).2.1
      · exact Finset.mem_union_right U hxS
    · intro p hp
      have hxU' : x ∈ U' := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · exact absurd (hS_in_B' h) hxB
      have hx_lt : x < Jσ.n := by
        rcases Finset.mem_union.mp hxU' with hxU | hxF
        · exact absurd (hU_in_B' hxU) hxB
        · exact Finset.mem_range.mp (Finset.mem_filter.mp hxF).1
      by_cases hpU : p ∈ U
      · exact Finset.mem_union_left S hpU
      · apply Finset.mem_union_right U
        apply hNbr_sub
        rw [mem_omittedCompNbrs_iff ⟨hx_lt, hxB⟩] at hp
        obtain ⟨hpB', w, hw, hreach, hwp⟩ := hp
        have hwU' : w ∈ U' := by
          rcases Finset.mem_union.mp hxU' with hxU | hxF
          · exact absurd (hU_in_B' hxU) hxB
          · obtain ⟨_, _, u, huU, hu_nbr⟩ := Finset.mem_filter.mp hxF
            apply Finset.mem_union_right
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨hw.1, hw.2, u, huU, ?_⟩
            rw [mem_omittedCompNbrs_iff hw]
            rw [mem_omittedCompNbrs_iff ⟨hx_lt, hxB⟩] at hu_nbr
            obtain ⟨huB', w', hw', hr', hwu⟩ := hu_nbr
            exact ⟨huB', w', hw', hreach.symm.trans hr', hwu⟩
        have hp_notU' : p ∉ U' := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hpU h1
          · exact (Finset.mem_filter.mp h2).2.1 hpB'
        exact Graph.mem_openNbr.mpr ⟨lt_of_lt_of_le (Finset.mem_range.mp hpB') hTn_le, hp_notU', w, hwU', hwp⟩
  -- For each piece `c : Fin W.numC`, let `priv c` be the σ-image of piece `c`'s private vertices in `J`.
  let priv : Fin W.numC → Finset ℕ := fun c =>
    (Finset.range (W.P_new c).graph.n).filter (fun z => W.A_new.emb c z ∉ Finset.range W.C_R.n)
      |>.image (fun z => σ (W.A_new.emb c z))
  have hpriv_card : ∀ c : Fin W.numC, (priv c).card ≤ M := fun c =>
    le_trans Finset.card_image_le
      (le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (by rw [Finset.card_range]; exact W.rep_order_le c))
  -- Every vertex `x < Jσ.n` with `x ∉ Rσ` belongs to a unique `priv c`!
  have hpriv_cover : ∀ x < Jσ.n, x ∉ Rσ → ∃ c : Fin W.numC, x ∈ priv c := by
    intro x hx hxR
    have hx_lt : σ_inv x < J.n := hσ.2.1 x hx
    have hx_notR : σ_inv x ∉ Finset.range W.C_R.n := fun h =>
      hxR (Finset.mem_image.mpr ⟨σ_inv x, h, hσ.2.2.2 x hx⟩)
    rcases W.A_new.vert_cover (σ_inv x) hx_lt with hR | ⟨c, z, hz, hemb⟩
    · exact absurd hR hx_notR
    · refine ⟨c, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, ?_⟩, ?_⟩⟩
      · rwa [hemb]
      · rw [hemb, hσ.2.2.2 x hx]
  have hpriv_disj : ∀ c₁ c₂ : Fin W.numC, c₁ ≠ c₂ → Disjoint (priv c₁) (priv c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨z2, hz2, hEq⟩ := Finset.mem_image.mp hx2
    have h1 := Finset.mem_filter.mp hz1
    have h2 := Finset.mem_filter.mp hz2
    have hemb_eq := hσ.injOn (W.A_new.emb_lt c₂ z2 (Finset.mem_range.mp h2.1))
      (W.A_new.emb_lt c₁ z1 (Finset.mem_range.mp h1.1)) hEq
    exact h1.2 (W.A_new.private_disjoint c₁ c₂ hne z1 (Finset.mem_range.mp h1.1)
      z2 (Finset.mem_range.mp h2.1) hemb_eq.symm)
  have hpriv_adj_same : ∀ {x y : ℕ} {c : Fin W.numC}, x ∈ priv c → y < Jσ.n → y ∉ Rσ →
      Jσ.adj.Adj x y → y ∈ priv c := by
    intro x y c hx hy hyR hxy
    obtain ⟨c₂, hy₂⟩ := hpriv_cover y hy hyR
    by_cases heq : c₂ = c
    · exact heq ▸ hy₂
    · exfalso
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hy₂
      have h1 := Finset.mem_filter.mp hz1
      have h2 := Finset.mem_filter.mp hz2
      have hadjJ : J.adj.Adj (W.A_new.emb c z1) (W.A_new.emb c₂ z2) :=
        (relabelGraph_adj_iff W.J_valid hσ
          (W.A_new.emb_lt c z1 (Finset.mem_range.mp h1.1))
          (W.A_new.emb_lt c₂ z2 (Finset.mem_range.mp h2.1))).mp hxy
      rcases (W.A_new.adj_iff _ _).mp hadjJ with hctx | ⟨i, a, ha, b, hb, _, hEa, hEb⟩
      · exact h1.2 (Finset.mem_range.mpr (W.C_R_valid.adj_lt hctx).1)
      · have hic1 : i = c := by
          by_contra hne'
          exact h1.2 (hEa ▸ W.A_new.private_disjoint i c hne' a ha z1 (Finset.mem_range.mp h1.1) hEa)
        have hic2 : i = c₂ := by
          by_contra hne'
          exact h2.2 (hEb ▸ W.A_new.private_disjoint i c₂ hne' b hb z2 (Finset.mem_range.mp h2.1) hEb)
        exact heq (hic2.symm.trans hic1)
  -- Star bags projected by `proj`:
  let centerBag : Finset ℕ := D₀.biUnion proj
  let leafBags : List (Finset ℕ) :=
    (List.finRange W.numC).map fun c => (D₀ ∪ (U' ∩ priv c)).biUnion proj
  let TD := starTD centerBag leafBags
  have hTD_k : TD.k = W.numC + 1 := by simp [TD, starTD_k, leafBags]
  have hD0_sub : D₀ ⊆ U' ∪ S := by
    intro x hx; rcases Finset.mem_union.mp hx with hS | hI
    · exact Finset.mem_union_right _ hS
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp hI).1
  have hleaf_sub : ∀ c : Fin W.numC, D₀ ∪ (U' ∩ priv c) ⊆ U' ∪ S := fun c =>
    Finset.union_subset hD0_sub (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
  -- Check bag size bound `≤ 3 * (2 * k - 2 + M)`
  have hbag_le : ∀ t : Fin TD.k, (TD.bag t).card ≤ 3 * (2 * k - 2 + M) := by
    intro ⟨t, ht⟩
    cases t with
    | zero =>
      rw [starTD_bag_zero]
      calc centerBag.card ≤ ∑ x ∈ D₀, (proj x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ D₀, 3 := Finset.sum_le_sum fun x hx => hproj_card x (hD0_sub hx)
        _ = D₀.card * 3 := by simp
        _ ≤ 3 * (2 * k - 2 + M) := by wr_omega
    | succ i =>
      have hi : i < leafBags.length := by simp [TD, starTD_k] at ht; wr_omega
      have hiC : i < W.numC := by simpa [leafBags] using hi
      rw [starTD_bag_succ centerBag leafBags hi]
      simp only [leafBags, List.getElem_map, List.getElem_finRange]
      have hcard_un : (D₀ ∪ (U' ∩ priv ⟨i, hiC⟩)).card ≤ 2 * k - 2 + M := by
        have h1 := Finset.card_union_le D₀ (U' ∩ priv ⟨i, hiC⟩)
        have h2 : (U' ∩ priv ⟨i, hiC⟩).card ≤ (priv ⟨i, hiC⟩).card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 := hpriv_card ⟨i, hiC⟩
        wr_omega
      calc ((D₀ ∪ (U' ∩ priv ⟨i, hiC⟩)).biUnion proj).card
          ≤ ∑ x ∈ D₀ ∪ (U' ∩ priv ⟨i, hiC⟩), (proj x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ D₀ ∪ (U' ∩ priv ⟨i, hiC⟩), 3 :=
            Finset.sum_le_sum fun x hx => hproj_card x (hleaf_sub ⟨i, hiC⟩ hx)
        _ = (D₀ ∪ (U' ∩ priv ⟨i, hiC⟩)).card * 3 := by simp
        _ ≤ 3 * (2 * k - 2 + M) := by wr_omega
  -- Helper: every `x ∈ U' ∪ S` lies in `D₀` or in `D₀ ∪ (U' ∩ priv c)` for some `c`!
  have hcover_raw : ∀ x ∈ U' ∪ S, x ∈ D₀ ∨ ∃ c : Fin W.numC, x ∈ U' ∩ priv c := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxU' | hxS
    · by_cases hxR : x ∈ Rσ
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxU', hxR⟩))
      · have hx_lt : x < Jσ.n := by
          rcases Finset.mem_union.mp hxU' with hxU | hxF
          · exact lt_of_lt_of_le (Finset.mem_range.mp (hU_in_B' hxU)) hTn_le
          · exact Finset.mem_range.mp (Finset.mem_filter.mp hxF).1
        obtain ⟨c, hc⟩ := hpriv_cover x hx_lt hxR
        exact Or.inr ⟨c, Finset.mem_inter.mpr ⟨hxU', hc⟩⟩
    · exact Or.inl (Finset.mem_union_left _ hxS)
  refine ⟨TD, ⟨⟨?_, ?_, starTD_isTree centerBag leafBags, ?_, ?_, ?_, ?_⟩,
    fun h => absurd h hUS_empty⟩, hbag_le⟩
  · -- treeEdges valid
    intro e he
    simp only [TD, starTD, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hk : TD.k = leafBags.length + 1 := starTD_k centerBag leafBags
    exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
  · -- treeEdges nodup
    simp only [TD, starTD, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a _ b _ hEq
    simp only [Function.comp_def, Sym2.eq_iff] at hEq
    wr_omega
  · -- every bag ⊆ U ∪ S
    intro ⟨t, ht⟩ v hv
    cases t with
    | zero =>
      rw [starTD_bag_zero] at hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      exact hproj_sub x (hD0_sub hx) hvx
    | succ i =>
      have hi : i < leafBags.length := by simp [TD, starTD_k] at ht; wr_omega
      rw [starTD_bag_succ centerBag leafBags hi] at hv
      have hiC : i < W.numC := by simpa [leafBags] using hi
      simp only [leafBags, List.getElem_map, List.getElem_finRange] at hv
      obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv
      exact hproj_sub x (hleaf_sub ⟨i, hiC⟩ hx) hvx
  · -- every vertex in `U ∪ S` is covered
    intro v hv
    have hvB' : v ∈ B' := by
      rcases Finset.mem_union.mp hv with hvU | hvS
      · exact hU_in_B' hvU
      · exact hS_in_B' hvS
    have hv_in_proj : v ∈ proj v := by simp [proj, hvB']
    have hv_raw : v ∈ U' ∪ S := by
      rcases Finset.mem_union.mp hv with hvU | hvS
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvU)
      · exact Finset.mem_union_right _ hvS
    rcases hcover_raw v hv_raw with hvD0 | ⟨c, hvc⟩
    · refine ⟨⟨0, by wr_omega⟩, ?_⟩
      rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨v, hvD0, hv_in_proj⟩
    · refine ⟨⟨c.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_⟩
      rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])]
      simp only [leafBags, List.getElem_map, List.getElem_finRange]
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hvc, hv_in_proj⟩
  · -- every edge in `edgesIn T (U ∪ S) ++ rimCliqueEdges S` is covered
    intro e he
    rcases List.mem_append.mp he with heT | heK
    · obtain ⟨he_mem, h1, h2⟩ := TreeDecomp.mem_edgesIn.mp heT
      have h1B : e.1 ∈ B' := by rcases Finset.mem_union.mp h1 with h | h; exact hU_in_B' h; exact hS_in_B' h
      have h2B : e.2 ∈ B' := by rcases Finset.mem_union.mp h2 with h | h; exact hU_in_B' h; exact hS_in_B' h
      by_cases heq : e.1 = e.2
      · rw [heq]
        have h2_raw : e.2 ∈ U' ∪ S := by
          rcases Finset.mem_union.mp h2 with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_right _ h
        rcases hcover_raw e.2 h2_raw with hD0 | ⟨c, hc⟩
        · refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩ <;> (rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.2, hD0, by simp [proj, h2B]⟩)
        · refine ⟨⟨c.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩ <;>
            (rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])];
             simp only [leafBags, List.getElem_map, List.getElem_finRange];
             exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_right _ hc, by simp [proj, h2B]⟩)
      · have hadjT : T.adj.Adj e.1 e.2 := ⟨heq, e, he_mem, Or.inl ⟨rfl, rfl⟩⟩
        rw [hT_adj, Graph.torso_adj_iff] at hadjT
        obtain ⟨_, _, _, hdirect | ⟨w, hw, h1n, h2n⟩⟩ := hadjT
        · -- Direct `Jσ` edge between `e.1` and `e.2`
          have h1_raw : e.1 ∈ U' ∪ S := by
            rcases Finset.mem_union.mp h1 with h | h; exact Finset.mem_union_left _ (Finset.mem_union_left _ h); exact Finset.mem_union_right _ h
          have h2_raw : e.2 ∈ U' ∪ S := by
            rcases Finset.mem_union.mp h2 with h | h; exact Finset.mem_union_left _ (Finset.mem_union_left _ h); exact Finset.mem_union_right _ h
          rcases hcover_raw e.1 h1_raw with h1D0 | ⟨c1, hc1⟩
          · rcases hcover_raw e.2 h2_raw with h2D0 | ⟨c2, hc2⟩
            · refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.1, h1D0, by simp [proj, h1B]⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.2, h2D0, by simp [proj, h2B]⟩
            · refine ⟨⟨c2.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c2.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_union_left _ h1D0, by simp [proj, h1B]⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c2.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_right _ hc2, by simp [proj, h2B]⟩
          · rcases hcover_raw e.2 h2_raw with h2D0 | ⟨c2, hc2⟩
            · refine ⟨⟨c1.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c1.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_union_right _ hc1, by simp [proj, h1B]⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c1.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_left _ h2D0, by simp [proj, h2B]⟩
            · -- Both `e.1 ∈ priv c1` and `e.2 ∈ priv c2`, adjacent in `Jσ` ⇒ `c1 = c2`!
              have h2_notR : e.2 ∉ Rσ := fun h => by
                obtain ⟨z2, hz2, hEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc2).2
                obtain ⟨r, hr, hEq2⟩ := Finset.mem_image.mp h
                have h2f := Finset.mem_filter.mp hz2
                have := hσ.injOn (W.A_new.emb_lt c2 z2 (Finset.mem_range.mp h2f.1))
                  (W.A_new.ctx_lt r hr) (hEq.trans hEq2.symm)
                exact h2f.2 (this ▸ hr)
              have h2_in_c1 : e.2 ∈ priv c1 :=
                hpriv_adj_same (Finset.mem_inter.mp hc1).2 (lt_of_lt_of_le (Finset.mem_range.mp h2B) hTn_le) h2_notR hdirect
              refine ⟨⟨c1.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c1.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_union_right _ hc1, by simp [proj, h1B]⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c1.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc2).1, h2_in_c1⟩), by simp [proj, h2B]⟩
        · -- Torso clique edge via component `w ∉ B'`!
          have h1_om : e.1 ∈ omittedCompNbrs Jσ B' w := by
            rw [mem_omittedCompNbrs_iff hw]
            obtain ⟨_, w', hw', hadj⟩ := Graph.mem_compOffNbr_iff.mp h1n
            obtain ⟨hw'1, hr⟩ := Graph.mem_compOff_iff.mp hw'
            exact ⟨h1B, w', hw'1, hr, hadj⟩
          have h2_om : e.2 ∈ omittedCompNbrs Jσ B' w := by
            rw [mem_omittedCompNbrs_iff hw]
            obtain ⟨_, w', hw', hadj⟩ := Graph.mem_compOffNbr_iff.mp h2n
            obtain ⟨hw'1, hr⟩ := Graph.mem_compOff_iff.mp hw'
            exact ⟨h2B, w', hw'1, hr, hadj⟩
          have hwnotB : w ∉ B' := hw.2
          by_cases h1U : e.1 ∈ U
          · have hwU' : w ∈ U' := Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw.1, hw.2, e.1, h1U, h1_om⟩)
            rcases hcover_raw w (Finset.mem_union_left _ hwU') with hwD0 | ⟨c, hwc⟩
            · refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨w, hwD0, by simp [proj, hwnotB, h1_om]⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨w, hwD0, by simp [proj, hwnotB, h2_om]⟩
            · refine ⟨⟨c.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hwc, by simp [proj, hwnotB, h1_om]⟩
              · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])]
                simp only [leafBags, List.getElem_map, List.getElem_finRange]
                exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hwc, by simp [proj, hwnotB, h2_om]⟩
          · by_cases h2U : e.2 ∈ U
            · have hwU' : w ∈ U' := Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw.1, hw.2, e.2, h2U, h2_om⟩)
              rcases hcover_raw w (Finset.mem_union_left _ hwU') with hwD0 | ⟨c, hwc⟩
              · refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
                · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨w, hwD0, by simp [proj, hwnotB, h1_om]⟩
                · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨w, hwD0, by simp [proj, hwnotB, h2_om]⟩
              · refine ⟨⟨c.1 + 1, by rw [hTD_k]; wr_omega⟩, ?_, ?_⟩
                · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])]
                  simp only [leafBags, List.getElem_map, List.getElem_finRange]
                  exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hwc, by simp [proj, hwnotB, h1_om]⟩
                · rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c.2])]
                  simp only [leafBags, List.getElem_map, List.getElem_finRange]
                  exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_union_right _ hwc, by simp [proj, hwnotB, h2_om]⟩
            · -- Neither in `U` ⇒ both in `S ⊆ D₀`, covered by center bag `0`!
              have h1S : e.1 ∈ S := (Finset.mem_union.mp h1).resolve_left h1U
              have h2S : e.2 ∈ S := (Finset.mem_union.mp h2).resolve_left h2U
              refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_union_left _ h1S, by simp [proj, h1B]⟩
              · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_left _ h2S, by simp [proj, h2B]⟩
    · -- Clique edge on `S` ⇒ both endpoints in `S ⊆ D₀`, covered by center bag `0`!
      have h1S : e.1 ∈ S := (mem_rimCliqueEdges_iff.mp heK).1
      have h2S : e.2 ∈ S := (mem_rimCliqueEdges_iff.mp heK).2.1
      refine ⟨⟨0, by wr_omega⟩, ?_, ?_⟩
      · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_union_left _ h1S, by simp [proj, hS_in_B' h1S]⟩
      · rw [starTD_bag_zero]; exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_union_left _ h2S, by simp [proj, hS_in_B' h2S]⟩
  · -- Running intersection (connectedness in the star tree!)
    intro v hv
    have hvB' : v ∈ B' := by rcases Finset.mem_union.mp hv with h | h; exact hU_in_B' h; exact hS_in_B' h
    by_cases hv0 : v ∈ centerBag
    · -- `v` is in center bag `0` ⇒ every node containing `v` is adjacent to `0` (or IS `0`)!
      have h0_mem : (⟨0, by wr_omega⟩ : Fin TD.k) ∈ {t : Fin TD.k | v ∈ TD.bag t} := by
        change v ∈ TD.bag 0; rw [starTD_bag_zero]; exact hv0
      refine { nonempty := ⟨⟨⟨0, by wr_omega⟩, h0_mem⟩⟩, preconnected := fun a b => ?_ }
      have hto : ∀ x : {t : Fin TD.k | v ∈ TD.bag t},
          (TD.tree.induce {t : Fin TD.k | v ∈ TD.bag t}).Reachable ⟨⟨0, by wr_omega⟩, h0_mem⟩ x := fun x => by
        by_cases hx0 : x.1.1 = 0
        · rw [show x = ⟨⟨0, by wr_omega⟩, h0_mem⟩ from Subtype.ext (Fin.ext hx0)]
        · exact SimpleGraph.Adj.reachable ((starTD_tree_adj centerBag leafBags ⟨0, by rw [hTD_k]; wr_omega⟩ x.1).mpr
            (Or.inl ⟨rfl, Nat.pos_of_ne_zero hx0⟩))
      exact (hto a).symm.trans (hto b)
    · -- `v ∉ centerBag`: then `v ∉ D₀`, so `v ∈ U \ Rσ` lies in a unique `priv c_v`, and ANY leaf
      -- bag containing `v` must be `c_v` (otherwise a walk from `priv c` to `v ∈ priv c_v` in
      -- `Jσ - B'` crosses `Rσ`, putting `v ∈ centerBag`!).
      have hv_notD0 : v ∉ D₀ := fun h => hv0 (Finset.mem_biUnion.mpr ⟨v, h, by simp [proj, hvB']⟩)
      have hv_notS : v ∉ S := fun h => hv_notD0 (Finset.mem_union_left _ h)
      have hvU : v ∈ U := (Finset.mem_union.mp hv).resolve_right hv_notS
      have hv_notR : v ∉ Rσ := fun h => hv_notD0 (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvU, h⟩))
      obtain ⟨c_v, hcv⟩ := hpriv_cover v (lt_of_lt_of_le (Finset.mem_range.mp hvB') hTn_le) hv_notR
      have huniq : ∀ t : Fin TD.k, v ∈ TD.bag t → t = ⟨c_v.1 + 1, by rw [hTD_k]; wr_omega⟩ := by
        intro ⟨t, ht⟩ hvt
        cases t with
        | zero => rw [starTD_bag_zero] at hvt; exact absurd hvt hv0
        | succ i =>
          have hi : i < leafBags.length := by simp [TD, starTD_k] at ht; wr_omega
          have hiC : i < W.numC := by simpa [leafBags] using hi
          rw [starTD_bag_succ centerBag leafBags hi] at hvt
          simp only [leafBags, List.getElem_map, List.getElem_finRange] at hvt
          obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hvt
          rcases Finset.mem_union.mp hx with hxD0 | hxc
          · exact absurd (Finset.mem_biUnion.mpr ⟨x, hxD0, hvx⟩) hv0
          · obtain ⟨hxU', hx_priv⟩ := Finset.mem_inter.mp hxc
            apply Fin.ext; dsimp only; congr 1
            by_contra hne_i
            have hne_c : (⟨i, hiC⟩ : Fin W.numC) ≠ c_v := fun h => hne_i (congrArg Fin.val h)
            dsimp only [proj] at hvx
            split_ifs at hvx with hxB
            · rw [← Finset.mem_singleton.mp hvx] at hx_priv
              exact Finset.disjoint_left.mp (hpriv_disj ⟨i, hiC⟩ c_v hne_c) hx_priv hcv
            · -- Walk from `x ∈ priv ⟨i, hiC⟩` to a neighbour `w` of `v ∈ priv c_v` inside `Jσ - B'`!
              have hx_lt : x < Jσ.n := by
                rcases Finset.mem_union.mp hxU' with hxU | hxF
                · exact absurd (hU_in_B' hxU) hxB
                · exact Finset.mem_range.mp (Finset.mem_filter.mp hxF).1
              rw [mem_omittedCompNbrs_iff ⟨hx_lt, hxB⟩] at hvx
              obtain ⟨_, w, hw, ⟨walk⟩, hwv⟩ := hvx
              have hhitR : ∀ {a b : {z | z < Jσ.n ∧ z ∉ B'}}
                  (q : (Jσ.adj.induce {z | z < Jσ.n ∧ z ∉ B'}).Walk a b),
                  b = ⟨w, hw⟩ → a.1 ∈ priv ⟨i, hiC⟩ →
                  ∃ r ∈ Rσ, ∃ hr1 : r < Jσ.n, ∃ hr2 : r ∉ B',
                    (Jσ.adj.induce {z | z < Jσ.n ∧ z ∉ B'}).Reachable a ⟨r, hr1, hr2⟩ := by
                intro a b q hb ha_priv
                induction q with
                | nil =>
                  subst hb
                  have hv_in := hpriv_adj_same ha_priv
                    (lt_of_lt_of_le (Finset.mem_range.mp hvB') hTn_le) hv_notR hwv
                  exact absurd hcv (Finset.disjoint_left.mp (hpriv_disj ⟨i, hiC⟩ c_v hne_c) hv_in)
                | @cons a1 a2 _ ha12 rest ih =>
                  by_cases ha2R : a2.1 ∈ Rσ
                  · exact ⟨a2.1, ha2R, a2.2.1, a2.2.2, SimpleGraph.Adj.reachable ha12⟩
                  · have ha2_priv := hpriv_adj_same ha_priv a2.2.1 ha2R ha12
                    obtain ⟨r, hrR, hr1, hr2, hrr⟩ := ih hb ha2_priv
                    exact ⟨r, hrR, hr1, hr2, (SimpleGraph.Adj.reachable ha12).trans hrr⟩
              obtain ⟨r, hrR, hr1, hr2, hxr⟩ := hhitR walk rfl hx_priv
              -- Now `r ∈ Rσ`, `r ∉ B'`, in the SAME `Jσ - B'` component as `x` (hence `r ∈ U' ∩ Rσ ⊆ D₀`
              -- and `v ∈ omittedCompNbrs Jσ B' r = proj r`), so `v ∈ centerBag`, contradiction!
              have hr_nbr_v : v ∈ omittedCompNbrs Jσ B' r := by
                rw [mem_omittedCompNbrs_iff ⟨hr1, hr2⟩]
                exact ⟨hvB', w, hw, hxr.symm.trans ⟨walk⟩, hwv⟩
              have hrU' : r ∈ U' := Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1, hr2, v, hvU, hr_nbr_v⟩)
              have hrD0 : r ∈ D₀ := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrU', hrR⟩)
              exact hv0 (Finset.mem_biUnion.mpr ⟨r, hrD0, by simp [proj, hr2, hr_nbr_v]⟩)
      have hcv_mem : (⟨c_v.1 + 1, by rw [hTD_k]; wr_omega⟩ : Fin TD.k) ∈ {t : Fin TD.k | v ∈ TD.bag t} := by
        change v ∈ TD.bag (c_v.1 + 1)
        rw [starTD_bag_succ centerBag leafBags (by simp [leafBags, c_v.2])]
        simp only [leafBags, List.getElem_map, List.getElem_finRange]
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvU, hcv⟩), by simp [proj, hvB']⟩
      refine { nonempty := ⟨⟨⟨c_v.1 + 1, by rw [hTD_k]; wr_omega⟩, hcv_mem⟩⟩, preconnected := fun a b => ?_ }
      have ha := huniq a.1 a.2
      have hb := huniq b.1 b.2
      rw [Subtype.ext (ha.trans hb.symm)]

end

/-! ## Section 4: Loop padding for `FindRim` threshold alignment -/

@[expose] public section

/-- Pad a graph `T` with `pad` loops at vertex `Ω.getD 0 0`. Preserves `T.n`, `T.adj`,
`FourNeighbourOff`, `SmallBoundaryBagBound`, nonplanarity of `rimAugGraph`, and cylindrical
rendition depth, while ensuring `T.size + pad = (padLoops T Ω pad).size`. -/
def padLoops (T : Graph) (Ω : List ℕ) (pad : ℕ) : Graph where
  n := T.n
  edges := T.edges ++ List.replicate pad (Ω.getD 0 0, Ω.getD 0 0)

/-- Convert a `RimAnswer` returned by `FindRim` on `(padLoops T Ω pad, Ω, d)` back to a `RimAnswer`
on `(T, Ω, d)`: shift flagged cycle edge IDs `≥ T.m + pad` down by `pad`, and drop any padded loop
indices `≥ T.m` from `insideEdges`. -/
def unpadRimAnswer (mT pad : ℕ) (A : RimAnswer) : RimAnswer where
  rim := A.rim
  rimEdges := A.rimEdges.map fun e => if e < mT then e else e - pad
  insideVerts := A.insideVerts
  insideEdges := A.insideEdges.filter fun e => decide (e < mT)

end

public section

@[simp] theorem padLoops_n (T : Graph) (Ω : List ℕ) (pad : ℕ) : (padLoops T Ω pad).n = T.n := rfl

@[simp] theorem padLoops_m (T : Graph) (Ω : List ℕ) (pad : ℕ) :
    (padLoops T Ω pad).m = T.m + pad := by
  simp [padLoops, Graph.m]

theorem padLoops_adj (T : Graph) (Ω : List ℕ) (pad : ℕ) :
    (padLoops T Ω pad).adj = T.adj := by
  ext u v; simp only [Graph.adj, padLoops, List.mem_append]
  constructor
  · rintro ⟨hne, e, he | hrep, hj⟩
    · exact ⟨hne, e, he, hj⟩
    · rw [List.mem_replicate] at hrep
      rcases hrep with ⟨_, rfl⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hne rfl).elim
  · rintro ⟨hne, e, he, hj⟩
    exact ⟨hne, e, Or.inl he, hj⟩

theorem padLoops_edge_orig {T : Graph} {Ω : List ℕ} {pad j : ℕ} (hj : j < T.m) :
    (padLoops T Ω pad).edge ⟨j, by rw [padLoops_m]; wr_omega⟩ = T.edge ⟨j, hj⟩ := by
  simp only [Graph.edge, padLoops]
  exact List.getElem_append_left hj

theorem padLoops_edge_pad {T : Graph} {Ω : List ℕ} {pad j : ℕ} (h1 : T.m ≤ j) (h2 : j < T.m + pad) :
    (padLoops T Ω pad).edge ⟨j, by rw [padLoops_m]; wr_omega⟩ = (Ω.getD 0 0, Ω.getD 0 0) := by
  simp only [Graph.edge, padLoops]
  rw [List.getElem_append_right (by simpa [Graph.m] using h1)]
  simp [List.getElem_replicate]

/-- Padding `T` with `pad` loops at `Ω.getD 0 0` preserves all six conditions of `RimHypotheses`. -/
theorem rimHypotheses_padLoops {T : Graph} {Ω : List ℕ} {d b : ℕ}
    (hH : RimHypotheses T Ω d b) (pad : ℕ) :
    RimHypotheses (padLoops T Ω pad) Ω d b := by
  obtain ⟨hS, hΩ4, ⟨R, hR, hCyl, hDep⟩, hnp, h4n, hsbb⟩ := hH
  have hS' : (Society.mk (padLoops T Ω pad) Ω).IsValid := by
    refine ⟨?_, hS.2.1, hS.2.2⟩
    intro e he
    rcases List.mem_append.mp he with heT | hrep
    · exact hS.1 e heT
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
      have h0 : Ω.getD 0 0 < T.n := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hS.2.2 _ (List.getElem_mem _)
      exact ⟨h0, h0⟩
  have hadj := padLoops_adj T Ω pad
  have hnp' : ¬ (rimAugGraph (padLoops T Ω pad) Ω).EmbedsIn 2 True := by
    intro hpl
    apply hnp
    rw [embedsIn_sphere_iff_adj_nodeMap (rimAugGraph_isValid hS)]
    rw [embedsIn_sphere_iff_adj_nodeMap (rimAugGraph_isValid hS')] at hpl
    obtain ⟨M, hMv, hMχ, hN, hAdj⟩ := hpl
    refine ⟨M, hMv, hMχ, hN, fun u v huv => hAdj u v ?_⟩
    obtain ⟨hne, e, he, hj⟩ := huv
    refine ⟨hne, e, ?_, hj⟩
    simp only [rimAugGraph, padLoops, List.mem_append] at he ⊢
    rcases he with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h4n' : FourNeighbourOff (padLoops T Ω pad) Ω := by
    intro U hUne hUsub
    have hnbr : (padLoops T Ω pad).openNbr U = T.openNbr U := by
      ext v; simp [Graph.mem_openNbr, hadj]
    rw [hnbr]; exact h4n U hUne hUsub
  have hsbb' : SmallBoundaryBagBound (padLoops T Ω pad) Ω d b := by
    intro U hUsub S' hS'_card
    have hnbr : (padLoops T Ω pad).openNbr U = T.openNbr U := by
      ext v; simp [Graph.mem_openNbr, hadj]
    dsimp only [S'] at hS'_card ⊢
    rw [hnbr] at hS'_card ⊢
    obtain ⟨D, hD, hDb⟩ := hsbb U hUsub hS'_card
    refine ⟨D, ⟨⟨hD.1.1, hD.1.2.1, hD.1.2.2.1, hD.1.2.2.2.1, hD.1.2.2.2.2.1, ?_,
      hD.1.2.2.2.2.2.2⟩, hD.2⟩, hDb⟩
    intro e he
    rcases List.mem_append.mp he with heIn | heClq
    · obtain ⟨he_mem, h1, h2⟩ := TreeDecomp.mem_edgesIn.mp heIn
      rcases List.mem_append.mp he_mem with heT | hrep
      · exact hD.1.2.2.2.2.2.1 e (List.mem_append_left _ (TreeDecomp.mem_edgesIn.mpr ⟨heT, h1, h2⟩))
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
        obtain ⟨t, ht⟩ := hD.1.2.2.2.2.1 (Ω.getD 0 0) h1
        exact ⟨t, ht, ht⟩
    · exact hD.1.2.2.2.2.2.1 e (List.mem_append_right _ heClq)
  have hRend' : ∃ R' : Rendition, R'.IsRendition ⟨padLoops T Ω pad, Ω⟩ ∧
      R'.IsCylindrical ∧ R'.DepthAtMost ⟨padLoops T Ω pad, Ω⟩ d :=
    exists_cylindrical_of_simpleShadow (T_simp := T) (T := padLoops T Ω pad) hS'.1 rfl hadj.symm hR hCyl hDep
  exact ⟨hS', hΩ4, hRend', hnp', h4n', hsbb'⟩

/-- Un-padding any valid `RimAnswer` on `(padLoops T Ω pad, Ω, d)` produces a valid `RimAnswer` on
`(T, Ω, d)`. -/
theorem unpadRimAnswer_isValid {T : Graph} {Ω : List ℕ} {d pad : ℕ} {A : RimAnswer}
    (hS : (Society.mk T Ω).IsValid) (hΩ4 : 4 ≤ Ω.length)
    (hA : A.IsValid (padLoops T Ω pad) Ω d) :
    (unpadRimAnswer T.m pad A).IsValid T Ω d := by
  classical
  obtain ⟨hWnd, hEnd, hCyc, hClt, hWsub, hWlt, hCW, hWoff, hEH_in, hDisj, hWinc, hWintact, hDep, hExt⟩ := hA
  let Tp := padLoops T Ω pad
  let F₀ := rimAugGraph T Ω
  let Fp := rimAugGraph Tp Ω
  let A' := unpadRimAnswer T.m pad A
  have hEH'_eq : A'.insideEdges.toFinset = A.insideEdges.toFinset.filter (· < T.m) := by
    ext e; simp [A', unpadRimAnswer]
  -- No edge of `A.rimEdges` can be a padded loop `j ∈ [T.m, T.m + pad)`, since `C` is a simple cycle!
  have hTp_m : Tp.m = T.m + pad := padLoops_m T Ω pad
  have hEC_not_pad : ∀ i : Fin A.rim.length,
      let e := A.rimEdges.getD i.1 0
      e < T.m ∨ (T.m + pad ≤ e ∧ e < T.m + pad + Ω.length) := by
    intro i
    obtain ⟨h1, h2, hjoin⟩ := hCyc.2.2.2.2.2 i
    have hlt_max : A.rimEdges.getD i.1 0 < T.m + pad + Ω.length := by rw [← hTp_m]; exact h2
    by_cases hlt : A.rimEdges.getD i.1 0 < T.m
    · exact Or.inl hlt
    · by_cases hge : T.m + pad ≤ A.rimEdges.getD i.1 0
      · exact Or.inr ⟨hge, hlt_max⟩
      · exfalso
        have hpad_e := padLoops_edge_pad (T := T) (Ω := Ω) (pad := pad) (j := A.rimEdges.getD i.1 0)
          (by wr_omega) (by wr_omega)
        have horig := rimAugGraph_edge_orig (J := Tp) (Ω := Ω) (j := A.rimEdges.getD i.1 0) (by rw [hTp_m]; wr_omega)
        have hfin : (⟨A.rimEdges.getD i.1 0, h1⟩ : Fin Fp.m) =
            ⟨A.rimEdges.getD i.1 0, by rw [rimAugGraph_m, hTp_m]; wr_omega⟩ := rfl
        rw [hfin, horig, hpad_e] at hjoin
        have hEq : A.rim[i] = A.rim[(i.1 + 1) % A.rim.length]'(Nat.mod_lt _ (Fin.pos i)) := by
          rcases hjoin with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ha.symm.trans hb
          · exact hb.symm.trans ha
        have hidx := (List.Nodup.getElem_inj_iff hCyc.2.1).mp hEq
        have h4C := hCyc.1; have hi := i.2
        by_cases hlast : i.1 + 1 < A.rim.length
        · rw [Nat.mod_eq_of_lt hlast] at hidx; wr_omega
        · have : i.1 + 1 = A.rim.length := by wr_omega
          rw [this, Nat.mod_self] at hidx; wr_omega
  have hEC'_get : ∀ i : Fin A.rim.length,
      A'.rimEdges.getD i.1 0 =
        if A.rimEdges.getD i.1 0 < T.m then A.rimEdges.getD i.1 0 else A.rimEdges.getD i.1 0 - pad := by
    intro i
    have hi_len : i.1 < A.rimEdges.length := by rw [hCyc.2.2.2.1]; exact i.2
    simp only [A', unpadRimAnswer]
    rw [List.getD_eq_getElem _ _ (by simp [hi_len]), List.getElem_map, List.getD_eq_getElem _ _ hi_len]
  refine ⟨hWnd, List.Nodup.filter _ hEnd, ?_, hClt, hWsub, hWlt, hCW, hWoff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsSimpleCycleCopies F₀ (T.m + Ω.length) (Finset.range (T.n + 1)) A'.rim A'.rimEdges`
    refine ⟨hCyc.1, hCyc.2.1, hCyc.2.2.1, by simp [unpadRimAnswer, hCyc.2.2.2.1], ?_, ?_⟩
    · simp only [unpadRimAnswer]
      refine List.Nodup.map_on ?_ hCyc.2.2.2.2.1
      intro e1 he1 e2 he2 hEq
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem he1
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem he2
      have hi1' : i1 < A.rim.length := by rw [← hCyc.2.2.2.1]; exact hi1
      have hi2' : i2 < A.rim.length := by rw [← hCyc.2.2.2.1]; exact hi2
      have h1 := hEC_not_pad ⟨i1, hi1'⟩
      have h2 := hEC_not_pad ⟨i2, hi2'⟩
      rw [List.getD_eq_getElem _ _ hi1] at h1
      rw [List.getD_eq_getElem _ _ hi2] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at hEq; exact hEq
      · simp only [h1, show ¬ A.rimEdges[i2] < T.m by wr_omega, ↓reduceIte] at hEq; wr_omega
      · simp only [show ¬ A.rimEdges[i1] < T.m by wr_omega, h2, ↓reduceIte] at hEq; wr_omega
      · simp only [show ¬ A.rimEdges[i1] < T.m by wr_omega, show ¬ A.rimEdges[i2] < T.m by wr_omega, ↓reduceIte] at hEq
        wr_omega
    · intro i
      obtain ⟨h1, h2, hjoin⟩ := hCyc.2.2.2.2.2 i
      rw [hEC'_get i]
      rcases hEC_not_pad i with hlt | ⟨hge, hhi⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨by rw [rimAugGraph_m]; wr_omega, by wr_omega, ?_⟩
        rw [rimAugGraph_edge_orig hlt]
        have hfin : (⟨A.rimEdges.getD i.1 0, h1⟩ : Fin Fp.m) =
            ⟨A.rimEdges.getD i.1 0, by rw [rimAugGraph_m, hTp_m]; wr_omega⟩ := rfl
        rw [hfin, rimAugGraph_edge_orig (by rw [hTp_m]; wr_omega), padLoops_edge_orig hlt] at hjoin
        exact hjoin
      · simp only [show ¬ A.rimEdges.getD i.1 0 < T.m by wr_omega, ↓reduceIte]
        have hsub_lt : A.rimEdges.getD i.1 0 - pad < T.m + Ω.length := by wr_omega
        refine ⟨by rw [rimAugGraph_m]; wr_omega, hsub_lt, ?_⟩
        let idx := A.rimEdges.getD i.1 0 - (T.m + pad)
        have hidx : idx < Ω.length := by wr_omega
        have heq1 : A.rimEdges.getD i.1 0 - pad = T.m + idx := by wr_omega
        have heq2 : A.rimEdges.getD i.1 0 = Tp.m + idx := by rw [hTp_m]; wr_omega
        have hfin1 : (⟨A.rimEdges.getD i.1 0 - pad, by rw [rimAugGraph_m]; wr_omega⟩ : Fin F₀.m) =
            ⟨T.m + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext heq1
        have hfin2 : (⟨A.rimEdges.getD i.1 0, h1⟩ : Fin Fp.m) =
            ⟨Tp.m + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext heq2
        rw [hfin1, rimAugGraph_edge_flagged hidx]
        rw [hfin2, rimAugGraph_edge_flagged hidx] at hjoin
        exact hjoin
  · -- `E_H' ⊆ T.m` with both ends in `W`
    intro j hj
    rw [hEH'_eq, Finset.mem_filter] at hj
    obtain ⟨hj1, hj_lt⟩ := hj
    obtain ⟨_, h1, h2⟩ := hEH_in j hj1
    refine ⟨hj_lt, ?_, ?_⟩
    · rwa [← padLoops_edge_orig (Ω := Ω) (pad := pad) hj_lt]
    · rwa [← padLoops_edge_orig (Ω := Ω) (pad := pad) hj_lt]
  · -- `Disjoint E_H' E_C'.toFinset`
    rw [Finset.disjoint_left]; intro j hjH hjC
    rw [hEH'_eq, Finset.mem_filter] at hjH
    rw [List.mem_toFinset] at hjC
    obtain ⟨e, heC, hEq⟩ := List.mem_map.mp hjC
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heC
    have hi' : i < A.rim.length := by rw [← hCyc.2.2.2.1]; exact hi
    have hnp := hEC_not_pad ⟨i, hi'⟩
    rw [List.getD_eq_getElem _ _ hi] at hnp
    rcases hnp with hlt | ⟨hge, _⟩
    · simp only [hlt, ↓reduceIte] at hEq
      exact Finset.disjoint_left.mp hDisj hjH.1 (List.mem_toFinset.mpr (hEq ▸ List.getElem_mem hi))
    · simp only [show ¬ A.rimEdges[i] < T.m by wr_omega, ↓reduceIte] at hEq
      wr_omega
  · -- every `T`-edge incident to `W \ C` lies in `E_H'`
    intro j hj
    rw [hEH'_eq, Finset.mem_filter]
    refine ⟨?_, j.2⟩
    have h1 := hWinc ⟨j.1, by simp; wr_omega⟩
    have hedge_eq : Tp.edge ⟨j.1, by simp [Tp]; wr_omega⟩ = T.edge j := padLoops_edge_orig j.2
    rw [hedge_eq] at h1
    exact h1 hj
  · -- intactness in `V_F = Finset.range (T.n + 1)`
    intro v _ u hu _
    exact Finset.mem_range.mpr hu
  · -- depth of `(edgeSubsetGraph T E_H', C)` ≤ `d`: `edgeSubsetGraph T E_H'` has the EXACT same `adj` as `edgeSubsetGraph Tp E_H`!
    have hadj_eq : (edgeSubsetGraph T A'.insideEdges.toFinset).adj =
        (edgeSubsetGraph Tp A.insideEdges.toFinset).adj := by
      ext u v; simp only [Graph.adj, edgeSubsetGraph, List.mem_filterMap,
        List.mem_finRange, true_and]
      constructor
      · rintro ⟨hne, e, ⟨j, hj⟩, hjoin⟩
        split_ifs at hj with hjE
        · injection hj with hj; subst hj
          rw [hEH'_eq, Finset.mem_filter] at hjE
          refine ⟨hne, Tp.edge ⟨j.1, by simp [Tp]; wr_omega⟩,
            ⟨⟨j.1, by simp [Tp]; wr_omega⟩, by simp [hjE.1]⟩, ?_⟩
          rwa [padLoops_edge_orig j.2]
      · rintro ⟨hne, e, ⟨j, hj⟩, hjoin⟩
        split_ifs at hj with hjE
        · injection hj with hj; subst hj
          by_cases hlt : j.1 < T.m
          · refine ⟨hne, T.edge ⟨j.1, hlt⟩, ⟨⟨j.1, hlt⟩, ?_⟩, ?_⟩
            · simp [hEH'_eq, hjE, hlt]
            · rwa [← padLoops_edge_orig (Ω := Ω) (pad := pad) hlt]
          · exfalso
            have hpad := padLoops_edge_pad (T := T) (Ω := Ω) (pad := pad) (j := j.1)
              (by wr_omega) (by simpa [Tp] using j.2)
            rw [hpad] at hjoin
            rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
    have hdep_le : (Society.mk (edgeSubsetGraph T A'.insideEdges.toFinset) A.rim).depth ≤ d := by
      rw [Society.depth_le_iff]
      intro Tr hTr
      -- Map `Tr` into `edgeSubsetGraph Tp A.insideEdges.toFinset` using `hadj_eq`!
      have hG1 : (edgeSubsetGraph T A'.insideEdges.toFinset).IsValid := by
        intro e he; simp only [edgeSubsetGraph, List.mem_filterMap] at he
        obtain ⟨j, _, hj⟩ := he; split_ifs at hj; injection hj with hj; subst hj
        exact hS.1 _ (List.getElem_mem j.2)
      have hG2 : (edgeSubsetGraph Tp A.insideEdges.toFinset).IsValid := by
        intro e he; simp only [edgeSubsetGraph, List.mem_filterMap] at he
        obtain ⟨j, _, hj⟩ := he; split_ifs at hj; injection hj with hj; subst hj
        obtain ⟨_, h1, h2⟩ := hEH_in j.1 ‹_›
        exact ⟨hWlt _ h1, hWlt _ h2⟩
      obtain ⟨hpaths, hdisj, A_seg, B_seg, hAs, hBs, hAB, hends⟩ := hTr
      have hex_p : ∀ i : Fin Tr.paths.length, ∃ Q : Path,
          Q.IsPathIn (edgeSubsetGraph Tp A.insideEdges.toFinset) {v | v < Tp.n}
            {j | j < (edgeSubsetGraph Tp A.insideEdges.toFinset).m} ∧
          Q.verts = Tr.paths[i].verts ∧ Q.first = Tr.paths[i].first ∧ Q.last = Tr.paths[i].last := by
        intro i
        obtain ⟨w, hw_path, hw_supp⟩ := societyPath_to_walk (hpaths _ (List.getElem_mem i.2)).1
        have hcast : ∀ {g1 g2 : SimpleGraph ℕ} (h : g1 = g2) {a b : ℕ} (p : g1.Walk a b),
            p.IsPath → ∃ p' : g2.Walk a b, p'.IsPath ∧ p'.support = p.support := by
          rintro g1 g2 rfl _ _ p hp; exact ⟨p, hp, rfl⟩
        obtain ⟨w', hw'_path, hw'_supp⟩ := hcast hadj_eq w hw_path
        have hf_lt : Tr.paths[i].first < (edgeSubsetGraph Tp A.insideEdges.toFinset).n :=
          (hpaths _ (List.getElem_mem i.2)).1.2.2.2.1 _ (path_first_mem (hpaths _ (List.getElem_mem i.2)).1.1)
        obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath hG2 w' hw'_path hf_lt
        exact ⟨Q, hQ, hQv.trans (hw'_supp.trans hw_supp), hQf, hQl⟩
      choose Q hQ_in hQ_v hQ_f hQ_l using hex_p
      let Tr' : Transaction := ⟨List.ofFn Q⟩
      have hTr' : Tr'.IsTransaction ⟨edgeSubsetGraph Tp A.insideEdges.toFinset, A.rim⟩ := by
        refine ⟨?_, ?_, A_seg, B_seg, hAs, hBs, hAB, ?_⟩
        · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
          refine ⟨hQ_in i, fun v hv => ?_⟩
          have hinner : (Q i).inner = Tr.paths[i].inner := by unfold Path.inner; rw [hQ_v i]
          rw [hinner] at hv
          exact (hpaths _ (List.getElem_mem i.2)).2 v hv
        · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
          have hi' : i < Tr.paths.length := by simpa [Tr'] using hi
          have hj' : j < Tr.paths.length := by simpa [Tr'] using hj
          simp only [Tr', Fin.getElem_fin, List.getElem_ofFn, hQ_v] at hvi hvj
          exact hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) v hvi hvj
        · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
          rw [hQ_f i, hQ_l i]; exact hends _ (List.getElem_mem i.2)
      have hle := (Society.depth_le_iff.mp hDep) Tr' hTr'
      simpa [Tr'] using hle
    exact hdep_le
  · -- Exterior planarity: `exteriorWithHub T Ω ...` is a subgraph (same `adj`!) of `exteriorWithHub Tp Ω ...`
    have hE1_n : (exteriorWithHub T Ω (Finset.range (T.n + 1)) A.rim A.insideVerts.toFinset A'.insideEdges.toFinset).n = T.n + 2 := by
      simp [exteriorWithHub, freshHub]
    have hE2_n : (exteriorWithHub Tp Ω (Finset.range (Tp.n + 1)) A.rim A.insideVerts.toFinset A.insideEdges.toFinset).n = T.n + 2 := by
      simp [exteriorWithHub, freshHub, Tp]
    have hE1_valid : (exteriorWithHub T Ω (Finset.range (T.n + 1)) A.rim A.insideVerts.toFinset A'.insideEdges.toFinset).IsValid := by
      intro e he
      simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
        true_and, List.mem_map] at he
      rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
      · split_ifs at hj
        injection hj with hj; subst hj
        have hlt := rimAugGraph_isValid hS _ (List.getElem_mem j.2)
        rw [hE1_n]; simp only [Graph.edge, rimAugGraph_n] at hlt ⊢; wr_omega
      · rw [hE1_n]; have hclt := hClt c hc; simp only [freshHub, padLoops_n] at hclt ⊢; wr_omega
    have hE2_valid : (exteriorWithHub Tp Ω (Finset.range (Tp.n + 1)) A.rim A.insideVerts.toFinset A.insideEdges.toFinset).IsValid := by
      intro e he
      simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
        true_and, List.mem_map] at he
      rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
      · split_ifs at hj
        injection hj with hj; subst hj
        have hS' : (Society.mk Tp Ω).IsValid := by
          refine ⟨?_, hS.2.1, hS.2.2⟩
          intro e' he'; rcases List.mem_append.mp he' with h | h
          · exact hS.1 e' h
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
            have h0 : Ω.getD 0 0 < T.n := by
              rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hS.2.2 _ (List.getElem_mem _)
            exact ⟨h0, h0⟩
        have hlt := rimAugGraph_isValid hS' _ (List.getElem_mem j.2)
        rw [hE2_n]; simp only [Graph.edge, rimAugGraph_n, Tp, padLoops_n] at hlt ⊢; wr_omega
      · rw [hE2_n]; have hclt := hClt c hc; simp only [freshHub, Tp, padLoops_n] at hclt ⊢; wr_omega
    change (exteriorWithHub T Ω (Finset.range (rimAugGraph T Ω).n) A.rim A.insideVerts.toFinset A'.insideEdges.toFinset).EmbedsIn 2 True
    rw [rimAugGraph_n]
    rw [rimAugGraph_n] at hExt
    rw [embedsIn_sphere_iff_adj_nodeMap hE1_valid]
    rw [embedsIn_sphere_iff_adj_nodeMap hE2_valid] at hExt
    obtain ⟨M, hMv, hMχ, hN, hAdj⟩ := hExt
    refine ⟨M, hMv, hMχ, hN, fun u v huv => hAdj u v ?_⟩
    obtain ⟨hne, e, he, hjoin⟩ := huv
    refine ⟨hne, e, ?_, hjoin⟩
    simp only [exteriorWithHub, List.mem_append, List.mem_filterMap, List.mem_finRange,
      true_and, List.mem_map] at he ⊢
    rcases he with ⟨j, hj⟩ | ⟨c, hc, rfl⟩
    · split_ifs at hj with hcond
      injection hj with hj; subst hj
      left
      have hFp_m : (rimAugGraph Tp Ω).m = T.m + pad + Ω.length + Ω.length := by
        rw [rimAugGraph_m, hTp_m]
      have hj_lt : j.1 < T.m + Ω.length + Ω.length := (rimAugGraph_m T Ω) ▸ j.2
      have hTp_n : Tp.n = T.n := rfl
      by_cases hjm : j.1 < T.m
      · have hj_fp : j.1 < (rimAugGraph Tp Ω).m := by wr_omega
        refine ⟨⟨j.1, hj_fp⟩, ?_⟩
        have hnot : j.1 ∉ A.insideEdges.toFinset := fun h => hcond.1 (by simp [hEH'_eq, h, hjm])
        have hedge : (rimAugGraph Tp Ω).edge ⟨j.1, hj_fp⟩ = (rimAugGraph T Ω).edge j := by
          rw [rimAugGraph_edge_orig (by rw [hTp_m]; wr_omega), padLoops_edge_orig hjm, rimAugGraph_edge_orig hjm]
        rw [hedge, hTp_n]
        simp only [hnot, not_false_eq_true, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
      · have hj_fp : j.1 + pad < (rimAugGraph Tp Ω).m := by wr_omega
        refine ⟨⟨j.1 + pad, hj_fp⟩, ?_⟩
        have hnot : j.1 + pad ∉ A.insideEdges.toFinset := fun h => by
          obtain ⟨hlt, _, _⟩ := hEH_in _ h; simp at hlt; wr_omega
        have hedge : (rimAugGraph Tp Ω).edge ⟨j.1 + pad, hj_fp⟩ = (rimAugGraph T Ω).edge j := by
          by_cases hfl : j.1 < T.m + Ω.length
          · let idx := j.1 - T.m
            have hidx : idx < Ω.length := by wr_omega
            have h1 : (⟨j.1 + pad, hj_fp⟩ : Fin (rimAugGraph Tp Ω).m) =
                ⟨Tp.m + idx, by rw [hFp_m, hTp_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
            have h2 : j = ⟨T.m + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
            rw [h1, rimAugGraph_edge_flagged hidx, h2, rimAugGraph_edge_flagged hidx]
          · let idx := j.1 - (T.m + Ω.length)
            have hidx : idx < Ω.length := by wr_omega
            have h1 : (⟨j.1 + pad, hj_fp⟩ : Fin (rimAugGraph Tp Ω).m) =
                ⟨Tp.m + Ω.length + idx, by rw [hFp_m, hTp_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
            have h2 : j = ⟨T.m + Ω.length + idx, by rw [rimAugGraph_m]; wr_omega⟩ := Fin.ext (by dsimp [idx]; wr_omega)
            rw [h1, rimAugGraph_edge_hub hidx, h2, rimAugGraph_edge_hub hidx]; rfl
        rw [hedge, hTp_n]
        simp only [hnot, not_false_eq_true, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]
    · exact Or.inr ⟨c, hc, rfl⟩

/-! ## Section 5: Combined `RimHypotheses` assembly for Lemma 8.1 -/

/-- Combines `rs9Improper`, `exists_cylindrical_of_simpleShadow`, `not_rimAug_embedsIn_of_hasProperCross`,
`smallBoundaryBagBound_of_compaction_torso`, and `rimHypotheses_padLoops` to discharge all
preconditions of `FindRim` in Lemma 8.1. -/
theorem rimHypotheses_of_compaction_torso
    {G J T : Graph} {Ω_G Ω_T : List ℕ} {u M pad : ℕ}
    (hu : 4 ≤ u)
    (hSG : (Society.mk G Ω_G).IsValid)
    (hno_cr : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction ⟨G, Ω_G⟩ ∧
      Tr.IsCrooked Ω_G ∧ Tr.paths.length = u)
    (W : CompactionWitness G Ω_G.toFinset (2 * (3 * u + 7) + 2) M J)
    (hJ_cross : (Society.mk J (Ω_G.map W.embR)).HasProperCross)
    {σ σ_inv : ℕ → ℕ} (hσ : IsVertPerm J.n σ σ_inv)
    (hΩ_T : Ω_T = (Ω_G.map W.embR).map σ)
    (hΩ4 : 4 ≤ Ω_T.length)
    (hT_valid : T.IsValid)
    (hJ_σ_B : IsLinkedBag (relabelGraph σ J) Ω_T.toFinset (Finset.range T.n) 4)
    (hTn_le : T.n ≤ J.n)
    (hT_adj : T.adj = (relabelGraph σ J).torso (Finset.range T.n))
    {kT : ℕ} {portsT : Fin kT → Finset ℕ} {baseT : Graph}
    {P_Jσ P_T : ∀ i : Fin kT, Piece (portsT i)}
    (A_Jσ : EdgeAssembly (relabelGraph σ J) baseT (Finset.range T.n) portsT P_Jσ)
    (A_T : EdgeAssembly T baseT (Finset.range T.n) portsT P_T)
    (htermT : ∀ i : Fin kT, (P_Jσ i).terminalFolio = (P_T i).terminalFolio) :
    RimHypotheses (padLoops T Ω_T pad) Ω_T (3 * u + 7) (3 * (2 * (2 * (3 * u + 7) + 2) - 2 + M)) := by
  classical
  let d := 3 * u + 7
  let k := 2 * d + 2
  let Ω' := Ω_G.map W.embR
  let Jσ := relabelGraph σ J
  have hJσ : Jσ.IsValid := relabelGraph_isValid W.J_valid hσ.1
  have hΩ'_valid : (Society.mk J Ω').IsValid := by
    refine ⟨W.J_valid, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ hSG.2.1
      intro a ha b hb hEq
      have haR := W.hLinked.1 (List.mem_toFinset.mpr ha)
      have hbR := W.hLinked.1 (List.mem_toFinset.mpr hb)
      have := congrArg W.origV hEq
      rwa [W.origV_embR a haR, W.origV_embR b hbR] at this
    · intro v hv; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact W.A_new.ctx_lt _ (Finset.mem_range.mpr (W.embR_lt a (W.hLinked.1 (List.mem_toFinset.mpr ha))))
  have hST : (Society.mk T Ω_T).IsValid := by
    have hSJσ := relabelSociety_isValid hΩ'_valid hσ
    refine ⟨hT_valid, ?_, ?_⟩
    · rw [hΩ_T]; exact hSJσ.2.1
    · intro v hv; exact Finset.mem_range.mp (hJ_σ_B.1 (List.mem_toFinset.mpr hv))
  -- 1. Four-neighbour condition on `(T, Ω_T)` from `lemma_8_2_c`
  have h4n : FourNeighbourOff T Ω_T := by
    intro U hUne hUsub
    have hUB : U ⊆ Finset.range T.n := fun u hu => (Finset.mem_sdiff.mp (hUsub hu)).1
    have hUΩ : Disjoint U Ω_T.toFinset := Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hUsub hu)).2
    have h4 := lemma_8_2_c hJσ hJ_σ_B.1 hJ_σ_B.2.1 hJ_σ_B.2.2.2 hUne hUB hUΩ
    have htorso_eq : (relabelGraph σ J).torso (Finset.range T.n) = setTorso Jσ (Finset.range T.n) := by
      ext a b; rw [Graph.torso_adj_iff]
    have heq : T.openNbr U = torsoNbrs Jσ (Finset.range T.n) U := by
      ext v; simp only [Graph.mem_openNbr, torsoNbrs, Finset.mem_filter, Finset.mem_range, hT_adj, htorso_eq]
    rw [heq]; exact h4
  -- 2. Proper cross in `(T, Ω_T)` ⇒ `¬ (rimAugGraph T Ω_T).EmbedsIn 2 True`
  have hT_cross : (Society.mk T Ω_T).HasProperCross := by
    have hSJσ : (Society.mk Jσ Ω_T).IsValid := by
      have := relabelSociety_isValid hΩ'_valid hσ
      simpa only [relabelSociety, Jσ, hΩ_T, Ω'] using this
    have hJσ_cross : (Society.mk Jσ Ω_T).HasProperCross := by
      have := (relabelSociety_hasProperCross_iff hΩ'_valid hσ).mpr hJ_cross
      simpa only [relabelSociety, Jσ, hΩ_T, Ω'] using this
    rw [Society.hasProperCross_iff_hasCross hST]
    rw [Society.hasProperCross_iff_hasCross hSJσ] at hJσ_cross
    exact (exchange_hasCross_iff hJσ hT_valid A_Jσ.toAssembly A_T.toAssembly htermT hJ_σ_B.1).mp hJσ_cross
  have hnp : ¬ (rimAugGraph T Ω_T).EmbedsIn 2 True :=
    not_rimAug_embedsIn_of_hasProperCross hST hΩ4 hT_cross
  -- 3. No improper crooked transaction of order `u` in `(T, Ω_T)` (G → J → Jσ → T)
  have hno_J : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction ⟨J, Ω'⟩ ∧ Tr.IsCrooked Ω' ∧ Tr.paths.length = u := by
    rintro ⟨Tr, hTr, hcr, hlen⟩
    -- Build `J_unindexed`? No, `relabelGraph` on `G` doesn't change `G.n`, just extend `W.embR : W.R ≃ range W.C_R.n` to a perm of `Fin G.n`!
    have hCR_le_Gn : W.C_R.n ≤ G.n := by
      have hcard : (Finset.range W.C_R.n).card ≤ (Finset.range G.n).card := by
        have hinj : Set.InjOn W.origV (Finset.range W.C_R.n) := fun a ha b hb hEq => by
          have := congrArg W.embR hEq
          rwa [W.embR_origV a (Finset.mem_range.mp ha), W.embR_origV b (Finset.mem_range.mp hb)] at this
        exact Finset.card_le_card_of_injOn W.origV
          (fun i hi => W.hLinked.2.1 (W.origV_mem i (Finset.mem_range.mp hi))) hinj
      simpa using hcard
    -- Extend `W.embR : W.R ≃ range W.C_R.n` to a bijection `π : Fin G.n ≃ Fin G.n`!
    let S_out : Finset ℕ := Finset.range G.n \ W.R
    let T_out : Finset ℕ := Finset.range G.n \ Finset.range W.C_R.n
    have hcard_R : W.R.card = W.C_R.n := by
      have h1 : W.R.card ≤ W.C_R.n := by
        have := Finset.card_le_card_of_injOn W.embR
          (fun v hv => Finset.mem_range.mpr (W.embR_lt v hv))
          (fun a ha b hb hEq => by have := congrArg W.origV hEq; rwa [W.origV_embR a ha, W.origV_embR b hb] at this)
        simpa using this
      have h2 : W.C_R.n ≤ W.R.card := by
        have := Finset.card_le_card_of_injOn W.origV
          (fun i hi => W.origV_mem i (Finset.mem_range.mp hi))
          (fun a ha b hb hEq => by have := congrArg W.embR hEq; rwa [W.embR_origV a (Finset.mem_range.mp ha), W.embR_origV b (Finset.mem_range.mp hb)] at this)
        simpa using this
      wr_omega
    have hcard_out : S_out.card = T_out.card := by
      have hRsub : W.R ⊆ Finset.range G.n := W.hLinked.2.1
      have hCsub : Finset.range W.C_R.n ⊆ Finset.range G.n := Finset.range_mono hCR_le_Gn
      rw [Finset.card_sdiff_of_subset hRsub, Finset.card_sdiff_of_subset hCsub, Finset.card_range,
        Finset.card_range, hcard_R]
    obtain ⟨eOut⟩ := Fintype.truncEquivOfCardEq (show Fintype.card S_out = Fintype.card T_out by
      simp [Fintype.card_coe, hcard_out])
    let π : ℕ → ℕ := fun v =>
      if hv : v ∈ W.R then W.embR v
      else if hv2 : v ∈ S_out then (eOut ⟨v, hv2⟩).1
      else v
    let π_inv : ℕ → ℕ := fun v =>
      if hv : v < W.C_R.n then W.origV v
      else if hv2 : v ∈ T_out then (eOut.symm ⟨v, hv2⟩).1
      else v
    have hπ : IsVertPerm G.n π π_inv := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv
        dsimp only [π]
        split_ifs with h1 h2
        · exact lt_of_lt_of_le (W.embR_lt v h1) hCR_le_Gn
        · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (eOut ⟨v, h2⟩).2).1
        · exact hv
      · intro v hv
        dsimp only [π_inv]
        split_ifs with h1 h2
        · exact Finset.mem_range.mp (W.hLinked.2.1 (W.origV_mem v h1))
        · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (eOut.symm ⟨v, h2⟩).2).1
        · exact hv
      · intro v hv
        dsimp only [π, π_inv]
        by_cases h1 : v ∈ W.R
        · have hlt := W.embR_lt v h1
          simp only [dite_eq_left h1, dite_eq_left hlt, W.origV_embR v h1]
        · have h2 : v ∈ S_out := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, h1⟩
          have hmemT := (eOut ⟨v, h2⟩).2
          have hge : ¬ (eOut ⟨v, h2⟩).1 < W.C_R.n := by
            have := (Finset.mem_sdiff.mp hmemT).2; simpa using this
          simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hge, dite_eq_left hmemT]
          have hsub : (⟨(eOut ⟨v, h2⟩).1, hmemT⟩ : T_out) = eOut ⟨v, h2⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      · intro v hv
        dsimp only [π, π_inv]
        by_cases h1 : v < W.C_R.n
        · have hmemR := W.origV_mem v h1
          simp only [dite_eq_left h1, dite_eq_left hmemR, W.embR_origV v h1]
        · have h2 : v ∈ T_out := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, by simpa using h1⟩
          have hmemS := (eOut.symm ⟨v, h2⟩).2
          have hnotR : (eOut.symm ⟨v, h2⟩).1 ∉ W.R := (Finset.mem_sdiff.mp hmemS).2
          simp only [dite_eq_right h1, dite_eq_left h2, dite_eq_right hnotR, dite_eq_left hmemS]
          have hsub : (⟨(eOut.symm ⟨v, h2⟩).1, hmemS⟩ : S_out) = eOut.symm ⟨v, h2⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]
    let Gπ := relabelGraph π G
    have hGπ : Gπ.IsValid := relabelGraph_isValid hSG.1 hπ.1
    have hΩπ : Ω_G.map π = Ω' := List.map_congr_left fun v hv => by
      dsimp only [π]; rw [dite_eq_left (W.hLinked.1 (List.mem_toFinset.mpr hv))]
    -- Build `Assembly Gπ (Context.ofGraph W.C_R W.C_R_valid) (fun c => (W.ports c).image W.embR) (fun c => reindexPiece ...)`
    let P_orig' : ∀ c : Fin W.numC, Piece ((W.ports c).image W.embR) := fun c =>
      reindexPiece (fun v hv => W.origV_embR v (W.ports_sub c hv)) (W.P_orig c)
    have hA_Gπ : Assembly Gπ (Context.ofGraph W.C_R W.C_R_valid) (fun c => (W.ports c).image W.embR) P_orig' :=
      { ctx_lt := fun v hv => lt_of_lt_of_le (Finset.mem_range.mp hv) hCR_le_Gn
        ports_subset := fun c q hq => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_range.mpr (W.embR_lt p (W.ports_sub c hp))
        emb := fun c z => π (W.A_orig.emb c z)
        emb_lt := fun c z hz => hπ.1 _ (W.A_orig.emb_lt c z hz)
        emb_inj := fun c a ha b hb hEq =>
          W.A_orig.emb_inj c ha hb (hπ.injOn (W.A_orig.emb_lt c a ha) (W.A_orig.emb_lt c b hb) hEq)
        emb_port := fun c q hq => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          change π (W.A_orig.emb c ((W.P_orig c).portVert (W.origV (W.embR p)))) = W.embR p
          rw [W.origV_embR p (W.ports_sub c hp), W.A_orig.emb_port c p hp]
          dsimp only [π]; rw [dite_eq_left (W.ports_sub c hp)]
        emb_mem_ctx := fun c z hz => by
          have hlt := W.A_orig.emb_lt c z hz
          constructor
          · intro hmem
            have hinR : W.A_orig.emb c z ∈ W.R := by
              by_contra hnotR
              have hS2 : W.A_orig.emb c z ∈ S_out := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, hnotR⟩
              have hT2 := (eOut ⟨W.A_orig.emb c z, hS2⟩).2
              dsimp only [π] at hmem
              rw [dite_eq_right hnotR, dite_eq_left hS2] at hmem
              exact (Finset.mem_sdiff.mp hT2).2 hmem
            obtain ⟨p, hp, hpv⟩ := (W.A_orig.emb_mem_ctx c z hz).mp hinR
            refine ⟨W.embR p, Finset.mem_image_of_mem W.embR hp, ?_⟩
            change (W.P_orig c).portVert (W.origV (W.embR p)) = z
            rw [W.origV_embR p (W.ports_sub c hp)]; exact hpv
          · rintro ⟨q, hq, rfl⟩
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            change π (W.A_orig.emb c ((W.P_orig c).portVert (W.origV (W.embR p)))) ∈ Finset.range W.C_R.n
            rw [W.origV_embR p (W.ports_sub c hp), W.A_orig.emb_port c p hp]
            dsimp only [π]; rw [dite_eq_left (W.ports_sub c hp)]
            exact Finset.mem_range.mpr (W.embR_lt p (W.ports_sub c hp))
        private_disjoint := fun c1 c2 hne a ha b hb hEq => by
          have hEq' := hπ.injOn (W.A_orig.emb_lt c1 a ha) (W.A_orig.emb_lt c2 b hb) hEq
          have hinR : W.A_orig.emb c1 a ∈ W.R := W.A_orig.private_disjoint c1 c2 hne a ha b hb hEq'
          dsimp only [π]; rw [dite_eq_left hinR]; exact Finset.mem_range.mpr (W.embR_lt _ hinR)
        vert_cover := fun w hw => by
          by_cases h1 : w < W.C_R.n
          · exact Or.inl (Finset.mem_range.mpr h1)
          · have hw_lt : π_inv w < G.n := hπ.2.1 w hw
            rcases W.A_orig.vert_cover (π_inv w) hw_lt with hR | ⟨c, z, hz, hemb⟩
            · exfalso
              have h2 : w ∈ T_out := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hw, by simpa using h1⟩
              dsimp only [π_inv] at hR; rw [dite_eq_right h1, dite_eq_left h2] at hR
              exact (Finset.mem_sdiff.mp (eOut.symm ⟨w, h2⟩).2).2 hR
            · exact Or.inr ⟨c, z, hz, by rw [hemb, hπ.2.2.2 w hw]⟩
        adj_iff := fun {x y} => by
          constructor
          · intro hxy
            obtain ⟨hx, hy⟩ := hGπ.adj_lt hxy
            have hxyG : G.adj.Adj (π_inv x) (π_inv y) := by
              have h1 := (relabelGraph_adj_iff hSG.1 hπ (hπ.2.1 x hx) (hπ.2.1 y hy)).mp
              rw [hπ.2.2.2 x hx, hπ.2.2.2 y hy] at h1
              exact h1 hxy
            rcases (W.A_orig.adj_iff _ _).mp hxyG with hctx | ⟨c, a, ha, b, hb, hab, hEa, hEb⟩
            · left
              have hxR : π_inv x ∈ W.R := hctx.1
              have hyR : π_inv y ∈ W.R := hctx.2.1
              have hx_eq : x = W.embR (π_inv x) := by
                have h := hπ.2.2.2 x hx; dsimp only [π] at h; rw [dite_eq_left hxR] at h; exact h.symm
              have hy_eq : y = W.embR (π_inv y) := by
                have h := hπ.2.2.2 y hy; dsimp only [π] at h; rw [dite_eq_left hyR] at h; exact h.symm
              have hxCR : x < W.C_R.n := hx_eq ▸ W.embR_lt _ hxR
              have hyCR : y < W.C_R.n := hy_eq ▸ W.embR_lt _ hyR
              have hox : W.origV x = π_inv x := by conv_lhs => rw [hx_eq]; rw [W.origV_embR _ hxR]
              have hoy : W.origV y = π_inv y := by conv_lhs => rw [hy_eq]; rw [W.origV_embR _ hyR]
              exact (W.C_R_adj_iff x hxCR y hyCR).mpr (by rw [hox, hoy]; exact hxyG)
            · right; exact ⟨c, a, ha, b, hb, hab, by rw [hEa, hπ.2.2.2 x hx], by rw [hEb, hπ.2.2.2 y hy]⟩
          · rintro (hctx | ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
            · obtain ⟨hx, hy⟩ := W.C_R_valid.adj_lt hctx
              have hGadj := (W.C_R_adj_iff x hx y hy).mp hctx
              have h1 := (relabelGraph_adj_iff hSG.1 hπ (Finset.mem_range.mp (W.hLinked.2.1 (W.origV_mem x hx))) (Finset.mem_range.mp (W.hLinked.2.1 (W.origV_mem y hy)))).mpr hGadj
              have hpx : π (W.origV x) = x := by dsimp only [π]; rw [dite_eq_left (W.origV_mem x hx), W.embR_origV x hx]
              have hpy : π (W.origV y) = y := by dsimp only [π]; rw [dite_eq_left (W.origV_mem y hy), W.embR_origV y hy]
              rwa [hpx, hpy] at h1
            · have hGadj := (W.A_orig.adj_iff _ _).mpr (Or.inr ⟨c, a, ha, b, hb, hab, rfl, rfl⟩)
              exact (relabelGraph_adj_iff hSG.1 hπ (W.A_orig.emb_lt c a ha) (W.A_orig.emb_lt c b hb)).mpr hGadj }
    have hΩ'_sub : Ω'.toFinset ⊆ (Context.ofGraph W.C_R W.C_R_valid).verts := by
      intro v hv; rw [List.mem_toFinset] at hv; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact Finset.mem_range.mpr (W.embR_lt a (W.hLinked.1 (List.mem_toFinset.mpr ha)))
    have hGπ_ex := (exchange_improperCrooked_iff hGπ W.J_valid hA_Gπ W.A_new
      (fun c => (W.rep_term_eq c).symm) hΩ'_sub u).mpr ⟨Tr, hTr, hcr, hlen⟩
    have hG_ex := (relabelSociety_improperCrooked_iff hSG hπ).mp (by simpa only [relabelSociety, Gπ, hΩπ] using hGπ_ex)
    exact hno_cr hG_ex
  have hno_Jσ : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction ⟨Jσ, Ω_T⟩ ∧ Tr.IsCrooked Ω_T ∧ Tr.paths.length = u := by
    intro h
    exact hno_J ((relabelSociety_improperCrooked_iff hΩ'_valid hσ).mp (by simpa only [relabelSociety, Jσ, hΩ_T, Ω'] using h))
  have hno_T : ¬ ∃ Tr : Transaction, Tr.IsImproperTransaction ⟨T, Ω_T⟩ ∧ Tr.IsCrooked Ω_T ∧ Tr.paths.length = u := by
    intro h
    exact hno_Jσ ((exchange_improperCrooked_iff hJσ hT_valid A_Jσ.toAssembly A_T.toAssembly htermT hJ_σ_B.1 u).mpr h)
  -- 4. Build simple shadow `T_simp` of `T`, invoke `rs9Improper`, and lift back to `T`!
  let T_simp : Graph :=
    { n := T.n
      edges := ((List.range T.n).flatMap fun a =>
        ((List.range T.n).filter fun b => decide (a < b ∧ T.adj.Adj a b)).map fun b => (a, b)) }
  have hTs_valid : T_simp.IsValid := by
    intro e he
    simp only [T_simp, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at he
    obtain ⟨a, ha, b, ⟨hb, _, _⟩, rfl⟩ := he
    exact ⟨ha, hb⟩
  have hTs_simple : T_simp.IsSimple := by
    refine ⟨hTs_valid, ?_, ?_⟩
    · intro e he
      simp only [T_simp, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at he
      obtain ⟨a, _, b, ⟨_, hab, _⟩, rfl⟩ := he; wr_omega
    · -- `T_simp.edges.map Sym2.mk` is nodup since every edge has `a < b` and `(a, b)` appears once
      rw [List.nodup_iff_injective_getElem]
      have hnd_e : T_simp.edges.Nodup := by
        simp only [T_simp]
        refine List.nodup_flatMap.mpr ⟨fun a _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
          (List.Nodup.filter _ List.nodup_range), ?_⟩
        exact List.Pairwise.imp (fun {a1 a2} hne e he1 he2 => by
          obtain ⟨b1, _, rfl⟩ := List.mem_map.mp he1
          obtain ⟨b2, _, hEq⟩ := List.mem_map.mp he2
          exact hne (Prod.mk.inj hEq).1.symm) List.nodup_range
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      have hi' : i < T_simp.edges.length := by simpa using hi
      have hj' : j < T_simp.edges.length := by simpa using hj
      simp only [List.getElem_map, Sym2.eq_iff] at hEq
      have hlt_e : ∀ e ∈ T_simp.edges, e.1 < e.2 := by
        intro e he; simp only [T_simp, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at he
        obtain ⟨_, _, _, ⟨_, hab, _⟩, rfl⟩ := he; exact hab
      have h1 := hlt_e _ (List.getElem_mem hi')
      have h2 := hlt_e _ (List.getElem_mem hj')
      have hpeq : T_simp.edges[i]'hi' = T_simp.edges[j]'hj' := by
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext ha hb
        · wr_omega
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_e).mp hpeq)
  have hTs_adj : T_simp.adj = T.adj := by
    ext a b
    constructor
    · intro h
      obtain ⟨_, e, he, hj⟩ := h
      simp only [T_simp, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at he
      obtain ⟨x, _, y, ⟨_, _, hxy⟩, rfl⟩ := he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    · intro hab
      obtain ⟨ha, hb⟩ := hT_valid.adj_lt hab
      refine ⟨hab.ne, ?_⟩
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · refine ⟨(a, b), ?_, Or.inl ⟨rfl, rfl⟩⟩
        simp only [T_simp, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨a, ha, b, ⟨hb, hlt, hab⟩, rfl⟩
      · refine ⟨(b, a), ?_, Or.inr ⟨rfl, rfl⟩⟩
        simp only [T_simp, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨b, hb, a, ⟨ha, hgt, hab.symm⟩, rfl⟩
  have hSTs : (Society.mk T_simp Ω_T).IsValid := ⟨hTs_valid, hST.2.1, hST.2.2⟩
  have h4n_Ts : (Society.mk T_simp Ω_T).FourNeighbour := by
    intro U hUne hUsub
    have hUfin : U.Finite := Set.Finite.subset (Set.finite_lt_nat T.n) fun x hx => (hUsub x hx).1
    let Uf : Finset ℕ := hUfin.toFinset
    have hUf_ne : Uf.Nonempty := by obtain ⟨x, hx⟩ := hUne; exact ⟨x, hUfin.mem_toFinset.mpr hx⟩
    have hUf_sub : Uf ⊆ Finset.range T.n \ Ω_T.toFinset := by
      intro x hx
      have hxU := hUfin.mem_toFinset.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hUsub x hxU).1,
        fun h => (hUsub x hxU).2 (List.mem_toFinset.mp h)⟩
    have h4 := h4n Uf hUf_ne hUf_sub
    have heq_set : (Society.mk T_simp Ω_T).nbrs U = (T.openNbr Uf : Set ℕ) := by
      ext w
      simp only [Society.nbrs, Set.mem_ofPred_eq, Finset.mem_coe, Graph.mem_openNbr, hTs_adj]
      constructor
      · rintro ⟨hw, hwU, u, hu, hadj⟩
        exact ⟨hw, fun h => hwU (hUfin.mem_toFinset.mp h), u, hUfin.mem_toFinset.mpr hu, hadj⟩
      · rintro ⟨hw, hwU, u, hu, hadj⟩
        exact ⟨hw, fun h => hwU (hUfin.mem_toFinset.mpr h), u, hUfin.mem_toFinset.mp hu, hadj⟩
    rw [heq_set, Set.ncard_coe_finset]; exact h4
  have hno_Ts : ∀ Tr : Transaction, Tr.IsImproperTransaction ⟨T_simp, Ω_T⟩ →
      Tr.IsCrooked Ω_T → Tr.paths.length ≠ u := by
    intro Tr hTr hcr hlen
    apply hno_T
    obtain ⟨hpaths, hdisj, A_seg, B_seg, hAs, hBs, hAB, hends⟩ := hTr
    have hex_p : ∀ i : Fin Tr.paths.length, ∃ Q : Path,
        Q.IsPathIn T {v | v < T.n} {j | j < T.m} ∧
        Q.verts = Tr.paths[i].verts ∧ Q.first = Tr.paths[i].first ∧ Q.last = Tr.paths[i].last := by
      intro i
      obtain ⟨w, hw_path, hw_supp⟩ := societyPath_to_walk (hpaths _ (List.getElem_mem i.2))
      have hcast : ∀ {g1 g2 : SimpleGraph ℕ} (h : g1 = g2) {a b : ℕ} (p : g1.Walk a b),
          p.IsPath → ∃ p' : g2.Walk a b, p'.IsPath ∧ p'.support = p.support := by
        rintro g1 g2 rfl _ _ p hp; exact ⟨p, hp, rfl⟩
      obtain ⟨w', hw'_path, hw'_supp⟩ := hcast hTs_adj w hw_path
      have hf_lt : Tr.paths[i].first < T.n :=
        (hpaths _ (List.getElem_mem i.2)).2.2.2.1 _ (path_first_mem (hpaths _ (List.getElem_mem i.2)).1)
      obtain ⟨Q, hQ, hQv, hQf, hQl⟩ := walk_to_societyPath hT_valid w' hw'_path hf_lt
      exact ⟨Q, hQ, hQv.trans (hw'_supp.trans hw_supp), hQf, hQl⟩
    choose Q hQ_in hQ_v hQ_f hQ_l using hex_p
    let Tr' : Transaction := ⟨List.ofFn Q⟩
    have hTr'_ends : Tr'.ends = Tr.ends := by
      simp only [Transaction.ends, Tr']
      have heq : (List.ofFn Q).flatMap (fun P => [P.first, P.last]) =
          (List.finRange Tr.paths.length).flatMap (fun i => [Tr.paths[i].first, Tr.paths[i].last]) := by
        rw [List.ofFn_eq_map, List.flatMap_map]
        exact List.flatMap_congr fun i _ => by simp [hQ_f i, hQ_l i]
      rw [heq]; conv_rhs => rw [← List.ofFn_getElem (xs := Tr.paths), List.ofFn_eq_map, List.flatMap_map]
      simp only [Fin.getElem_fin]
    refine ⟨Tr', ⟨?_, ?_, A_seg, B_seg, hAs, hBs, hAB, ?_⟩, ?_, by simp [Tr', hlen]⟩
    · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP; exact hQ_in i
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj
      have hi' : i < Tr.paths.length := by simpa [Tr'] using hi
      have hj' : j < Tr.paths.length := by simpa [Tr'] using hj
      simp only [Tr', Fin.getElem_fin, List.getElem_ofFn, hQ_v] at hvi hvj
      exact hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) v hvi hvj
    · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      rw [hQ_f i, hQ_l i]; exact hends _ (List.getElem_mem i.2)
    · intro P hP; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
      rw [hTr'_ends, hQ_f i, hQ_l i]; exact hcr _ (List.getElem_mem i.2)
  obtain ⟨R_simp, hR_simp, hCyl_simp, hDep_simp⟩ := rs9Improper ⟨T_simp, Ω_T⟩ u hSTs hTs_simple h4n_Ts hu hno_Ts
  have hRend_T := exists_cylindrical_of_simpleShadow (T_simp := T_simp) (T := T) hT_valid rfl hTs_adj hR_simp hCyl_simp hDep_simp
  have hsbb := smallBoundaryBagBound_of_compaction_torso W hσ hΩ_T hJ_σ_B hTn_le hT_adj
  exact rimHypotheses_padLoops ⟨hST, hΩ4, hRend_T, hnp, h4n, hsbb⟩ pad

end

end MinorDecomp
