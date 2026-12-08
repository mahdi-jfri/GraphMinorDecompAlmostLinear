module

public import MinorDecomp.Society.FrameSplit
import MinorDecomp.Plane.Annulus
import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Crooked.CyclicOrder
import MinorDecomp.Torso.AddChords
import MinorDecomp.Society.Peel
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Depth bound for the new vortex in the mixed rendition (Lemma 8.7, Step 8)

This file formalizes Step 8 of the proof of **Lemma 8.7 (Lifting through terminal partitions)**
(Section 8) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* **Compact-piece routes (`remPiece_walk_le_two_ports`, `route_from_mark_to_C`):** Every marked
  exterior vertex `m ∈ M.V_ext` has a route `q` in `FS.P_ann` to `I.C` that either is trivial
  (`m ∈ I.C`) or, after leaving `m`, stays inside a single remaining piece `i` and uses at most
  two terminals `Q ⊆ I.ports i` (using `Piece.IsCompactPiece`).
* **Interval break cuts in `FS.P_ann` (`interval_partition_breaks`, `annulus_break_cut`):** For
  any interval partition `(A, B)` of the frontier `D`, pick the two break society vertices `b₁ ∈ A`,
  `b₂ ∈ B` with attached inside marks `m₁, m₂` and routes `q₁, q₂` to `I.C`. Adding at most three
  chords in distinct faces of `FS.M_ann` off `f_D_ann` shows via
  `NodeMap.no_alternating_contacts_crosses` that `S_ann = {b₁, b₂} ∪ V(q₁) ∪ V(q₂)` separates `A`
  and `B` in `FS.P_ann`.
* **Annulus transfer (`lemma_8_6_cut`) and counting (`annulus_vortex_society_depth_le`):** Applying
  Lemma 8.6 to `PlaneAnnulus FS.P_ann H_M D I.C` yields a separator `S_ann ∪ T_H` (`|T_H| ≤ I.d`) in
  `FS.P_ann.union H_M`. Projecting any family of pairwise vertex-disjoint `A–B` paths in the new
  vortex `c_new` onto `FS.P_ann.union H_M` and bounding the hits on each route `q_r` by
  `2 * k_priv + k_port ≤ |I.ports i_r| ≤ I.s` and `k_port ≤ 2` gives
  `depth(c_new, D) ≤ I.d + 2 * (I.s / 2) + 6`.
-/

namespace MinorDecomp

/-! ## Section 1: Compact-piece routes (`remPiece_walk_le_two_ports`, `route_from_mark_to_C`) -/

/-- Any walk in `(I.P_J i).graph.adj` hitting a vertex whose image is in `I.ports i` can be
truncated at its first such vertex. -/
private theorem walk_first_port (I : LiftInput) (i : Fin I.k) {x y : ℕ}
    (w : (I.P_J i).graph.adj.Walk x y)
    (hhit : ∃ z ∈ w.support, I.A_J.emb i z ∈ I.ports i) :
    ∃ (z : ℕ) (w₁ : (I.P_J i).graph.adj.Walk x z),
      z ∈ w.support ∧ I.A_J.emb i z ∈ I.ports i ∧
      (∀ t ∈ w₁.support, t ∈ w.support) ∧
      (∀ t ∈ w₁.support, t ≠ z → I.A_J.emb i t ∉ I.ports i) := by
  induction w with
  | nil =>
    obtain ⟨z, hz, hp⟩ := hhit
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, .nil, List.mem_singleton_self z, hp, fun t ht => ht, fun t ht hne => by
      simp at ht; exact (hne ht).elim⟩
  | @cons a b _ hab rest ih =>
    by_cases ha : I.A_J.emb i a ∈ I.ports i
    · refine ⟨a, .nil, List.mem_cons_self .., ha, fun t ht => ?_, fun t ht hne => ?_⟩
      · simp at ht; subst ht; exact List.mem_cons_self ..
      · simp at ht; exact (hne ht).elim
    · have hhit_rest : ∃ z ∈ rest.support, I.A_J.emb i z ∈ I.ports i := by
        obtain ⟨z, hz, hp⟩ := hhit
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (ha hp).elim
        · exact ⟨z, hz', hp⟩
      obtain ⟨z, w₁, hz, hp, hsub, hfirst⟩ := ih hhit_rest
      refine ⟨z, .cons hab w₁, List.mem_cons_of_mem a hz, hp, fun t ht => ?_, fun t ht hne => ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsub t ht')
      · rcases List.mem_cons.mp ht with rfl | ht'
        · exact ha
        · exact hfirst t ht' hne

/-- Every vertex on a walk in `(I.P_J i).graph.adj` starting at `< n` has `< n`. -/
private theorem piece_walk_support_lt (I : LiftInput) (i : Fin I.k) {a b : ℕ}
    (w : (I.P_J i).graph.adj.Walk a b) (ha : a < (I.P_J i).graph.n) :
    ∀ t ∈ w.support, t < (I.P_J i).graph.n := by
  induction w with
  | nil => intro t ht; simp at ht; exact ht ▸ ha
  | cons hab _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ha
    · exact ih (((I.P_J i).valid.adj_lt hab).2) t ht'

/-- **Compact-piece routing:** Between any two vertices `x, h₀` of a compact
piece `I.P_J i`, there is a walk in `(I.P_J i).graph.adj` whose vertices embed into at most two
terminals `Q ⊆ I.ports i`. -/
private theorem remPiece_walk_le_two_ports (I : LiftInput) (i : Fin I.k) {x h₀ : ℕ}
    (hx : x < (I.P_J i).graph.n) (hh₀ : h₀ < (I.P_J i).graph.n) :
    ∃ (w : (I.P_J i).graph.adj.Walk x h₀) (Q : Finset ℕ),
      Q ⊆ I.ports i ∧ Q.card ≤ 2 ∧
      ∀ y ∈ w.support, I.A_J.emb i y ∈ I.ports i → I.A_J.emb i y ∈ Q := by
  classical
  rcases I.hcompact i with ⟨hports_all, hclique⟩ | ⟨_, K, hKpriv, hKconn, hKadj⟩
  · by_cases hxh : x = h₀
    · subst hxh
      obtain ⟨px, hpx, rfl⟩ := hports_all x hx
      refine ⟨.nil, {px}, Finset.singleton_subset_iff.mpr hpx, by simp, fun y hy _ => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      subst hy
      rw [I.A_J.emb_port i px hpx]
      exact Finset.mem_singleton_self px
    · obtain ⟨px, hpx, rfl⟩ := hports_all x hx
      obtain ⟨ph, hph, rfl⟩ := hports_all h₀ hh₀
      have hne : px ≠ ph := fun h => hxh (congrArg _ h)
      refine ⟨.cons (hclique px hpx ph hph hne) .nil, {px, ph}, ?_, Finset.card_le_two, fun y hy _ => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact hpx; exact hph
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · rw [I.A_J.emb_port i px hpx]; simp
        · rw [I.A_J.emb_port i ph hph]; simp
  · obtain ⟨w0⟩ := remPiece_connected I i hx hh₀
    by_cases hhit : ∃ z ∈ w0.support, I.A_J.emb i z ∈ I.ports i
    · obtain ⟨y₁, w₁, hy₁_mem, hp₁_mem, _, hw₁_first⟩ := walk_first_port I i w0 hhit
      have hhit_rev : ∃ z ∈ w0.reverse.support, I.A_J.emb i z ∈ I.ports i := by
        obtain ⟨z, hz, hp⟩ := hhit
        exact ⟨z, by simpa using hz, hp⟩
      obtain ⟨y₂, w₂, hy₂_mem, hp₂_mem, _, hw₂_first⟩ := walk_first_port I i w0.reverse hhit_rev
      have hy₁_lt : y₁ < (I.P_J i).graph.n := piece_walk_support_lt I i w0 hx y₁ hy₁_mem
      have hy₂_lt : y₂ < (I.P_J i).graph.n := piece_walk_support_lt I i w0.reverse hh₀ y₂ hy₂_mem
      let p₁ := I.A_J.emb i y₁
      let p₂ := I.A_J.emb i y₂
      have hy₁_pv : y₁ = (I.P_J i).portVert p₁ :=
        I.A_J.emb_inj i hy₁_lt ((I.P_J i).portVert_lt p₁ hp₁_mem) (I.A_J.emb_port i p₁ hp₁_mem).symm
      have hy₂_pv : y₂ = (I.P_J i).portVert p₂ :=
        I.A_J.emb_inj i hy₂_lt ((I.P_J i).portVert_lt p₂ hp₂_mem) (I.A_J.emb_port i p₂ hp₂_mem).symm
      obtain ⟨k₁, hk₁K, hk₁_adj⟩ := hKadj p₁ hp₁_mem
      obtain ⟨k₂, hk₂K, hk₂_adj⟩ := hKadj p₂ hp₂_mem
      obtain ⟨wk_ind⟩ := hKconn.preconnected ⟨k₁, hk₁K⟩ ⟨k₂, hk₂K⟩
      let wk : (I.P_J i).graph.adj.Walk k₁ k₂ := wk_ind.map (SimpleGraph.Embedding.induce _).toHom
      have hwk_K : ∀ t ∈ wk.support, t ∈ K := by
        intro t ht
        obtain ⟨⟨v, hvK⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ wk_ind ▸ ht)
        exact hvK
      have hK_no_port : ∀ v ∈ K, I.A_J.emb i v ∉ I.ports i := by
        intro v hvK hvp
        have hvlt := (hKpriv v hvK).1
        have hpv := I.A_J.emb_inj i ((I.P_J i).portVert_lt _ hvp) hvlt (I.A_J.emb_port i _ hvp)
        exact (hKpriv v hvK).2 ⟨I.A_J.emb i v, hvp, hpv⟩
      have hadj1 : (I.P_J i).graph.adj.Adj y₁ k₁ := hy₁_pv ▸ hk₁_adj.symm
      have hadj2 : (I.P_J i).graph.adj.Adj k₂ y₂ := hy₂_pv ▸ hk₂_adj
      let w : (I.P_J i).graph.adj.Walk x h₀ :=
        w₁.append (.cons hadj1 (wk.append (.cons hadj2 w₂.reverse)))
      refine ⟨w, {p₁, p₂}, ?_, Finset.card_le_two, fun y hy hyp => ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact hp₁_mem; exact hp₂_mem
      · dsimp only [w] at hy
        rw [SimpleGraph.Walk.mem_support_append_iff] at hy
        rcases hy with hy1 | hy2
        · by_cases h : y = y₁
          · subst h; simp [p₁]
          · exact (hw₁_first y hy1 h hyp).elim
        · rcases List.mem_cons.mp hy2 with rfl | hy3
          · simp [p₁]
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hy3
            rcases hy3 with hyK | hy4
            · exact (hK_no_port y (hwk_K y hyK) hyp).elim
            · rcases List.mem_cons.mp hy4 with hyeq | hy5
              · exact (hK_no_port k₂ hk₂K (hyeq ▸ hyp)).elim
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy5
                by_cases h : y = y₂
                · subst h; simp [p₂]
                · exact (hw₂_first y hy5 h hyp).elim
    · refine ⟨w0, ∅, Finset.empty_subset _, by simp, fun y hy hp => (hhit ⟨y, hy, hp⟩).elim⟩

/-- Every edge of a remaining piece `i` (`¬ I.IsExteriorPiece i`) induces an adjacency in `I.M_graph`. -/
private theorem remPiece_adj_in_M_graph (I : LiftInput) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i)
    {x y : ℕ} (hxy : (I.P_J i).graph.adj.Adj x y) :
    I.M_graph.adj.Adj (I.A_J.emb i x) (I.A_J.emb i y) := by
  have hxlt : x < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hxy).1
  have hylt : y < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hxy).2
  have hne : I.A_J.emb i x ≠ I.A_J.emb i y := fun h => hxy.ne (I.A_J.emb_inj i hxlt hylt h)
  rcases hxy with ⟨_, e, he, hj⟩
  obtain ⟨f_idx, hf_lt, hfe⟩ := List.mem_iff_getElem.mp he
  let f : Fin (I.P_J i).graph.m := ⟨f_idx, hf_lt⟩
  let eJ : Fin I.J.m := I.A_J.pieceEdge i f
  have hkm : I.keepMEdge eJ = true := by
    rw [I.keepMEdge_eq_true_iff]
    intro j f' heq
    have hne_i : I.extList[j] ≠ i := fun h => hrem (h ▸ (I.mem_extList_iff _).mp (List.getElem_mem j.2))
    exact I.A_J.piece_edge_disjoint I.extList[j] i hne_i f' f heq
  have hmem_ctx : I.J.edge eJ ∈ I.C_M_graph.edges := by
    simp only [LiftInput.C_M_graph, LiftInput.mKeepEdges, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and]
    exact ⟨eJ, hkm, rfl⟩
  have hj' : Joins (I.J.edge eJ) (I.A_J.emb i x) (I.A_J.emb i y) := by
    have heq := I.A_J.pieceEdge_eq i f
    change I.J.edge eJ = (I.A_J.emb i ((I.P_J i).graph.edge f).1, I.A_J.emb i ((I.P_J i).graph.edge f).2) at heq
    have hf_eq : (I.P_J i).graph.edge f = e := hfe
    rw [heq, hf_eq]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  refine ⟨hne, I.J.edge eJ, ?_, hj'⟩
  change I.J.edge eJ ∈ (assemble I.C_M_graph I.portsExt I.PGext).edges
  simp only [assemble, List.mem_append]
  exact Or.inl hmem_ctx

/-- Lift a walk in `M.E_ext` whose vertices are all marks into a walk in `FS.P_ann.adj` with the
exact same support. -/
private theorem lift_mark_walk_to_P_ann {I : LiftInput} {M : MixedCylinder I} (FS : AnnulusSplit I M)
    {u v : ℕ} (q : M.E_ext.Walk u v) (hmarks : ∀ z ∈ q.support, IsMark I M z) :
    ∃ q' : FS.P_ann.adj.Walk u v, q'.support = q.support := by
  induction q with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b _ hab rest ih =>
    have ha : IsMark I M a := hmarks a (List.mem_cons_self ..)
    have hPab : FS.P_ann.adj.Adj a b := FS.hmark_edge_in_P_ann a b hab (Or.inl ha)
    obtain ⟨q', hq'⟩ := ih (fun z hz => hmarks z (List.mem_cons_of_mem a hz))
    exact ⟨.cons hPab q', by simp [hq']⟩

/-- **Route from any marked vertex to `I.C` inside `FS.P_ann`:**
Every mark `m ∈ M.V_ext` has a walk `q : FS.P_ann.adj.Walk m c₀` (`c₀ ∈ I.C`) which is either
trivial (`m ∈ I.C`, `q.support = [m]`), or stays (after `m`) inside a single remaining piece `i`
and meets at most two terminals `Q ⊆ I.ports i`. -/
private theorem route_from_mark_to_C (I : LiftInput) (M : MixedCylinder I) (FS : AnnulusSplit I M)
    {m : ℕ} (hmV : m ∈ M.V_ext) (hm : IsMark I M m) :
    ∃ (c₀ : ℕ) (_ : c₀ ∈ I.C) (q : FS.P_ann.adj.Walk m c₀),
      (m ∈ I.C ∧ q.support = [m]) ∨
      ∃ (i : Fin I.k) (_ : ¬ I.IsExteriorPiece i) (Q : Finset ℕ),
        Q ⊆ I.ports i ∧ Q.card ≤ 2 ∧
        ∀ z ∈ q.support, z ≠ m → z ∈ remVerts I i ∧ (z ∈ I.ports i → z ∈ Q) := by
  have hfrom_rem : ∀ (i : Fin I.k), ¬ I.IsExteriorPiece i →
      ∀ (u : ℕ), u ∈ M.V_ext → u ∈ remVerts I i →
      ∃ (c₀ : ℕ) (_ : c₀ ∈ I.C) (q : FS.P_ann.adj.Walk u c₀) (Q : Finset ℕ),
        Q ⊆ I.ports i ∧ Q.card ≤ 2 ∧
        ∀ z ∈ q.support, z ∈ remVerts I i ∧ (z ∈ I.ports i → z ∈ Q) := by
    intro i hrem u huV hu_rem
    rcases hu_rem with ⟨xu, hxu, rfl⟩
    by_cases huC : I.A_J.emb i xu ∈ I.C
    · by_cases hup : I.A_J.emb i xu ∈ I.ports i
      · refine ⟨I.A_J.emb i xu, huC, .nil, {I.A_J.emb i xu}, Finset.singleton_subset_iff.mpr hup,
          by simp, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact ⟨⟨xu, hxu, rfl⟩, fun _ => Finset.mem_singleton_self _⟩
      · refine ⟨I.A_J.emb i xu, huC, .nil, ∅, Finset.empty_subset _, by simp, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact ⟨⟨xu, hxu, rfl⟩, fun h => (hup h).elim⟩
    · have hu_not_cH : I.A_J.emb i xu ∉ I.cH.verts := fun hcH =>
        huC (M.hRM_cH_cap _ hcH (Finset.mem_sdiff.mp huV).1)
      obtain ⟨h₀, hh₀_lt, hh₀_cH⟩ := remPiece_meets_cH I hrem
      obtain ⟨w, Q, hQsub, hQcard, hwQ⟩ := remPiece_walk_le_two_ports I i hxu hh₀_lt
      obtain ⟨c₀, p, _, hc₀C, hpsupp, _, hpnoC'⟩ := remPiece_walk_to_C I hrem hxu hh₀_cH w
      have hc₀C' : c₀ ∈ I.C := hc₀C hu_not_cH
      obtain ⟨_, _, _, _, hC_sub, _, _, _, _⟩ := M.D_ext.f_in_some I.C rfl
      obtain ⟨qE, hqE⟩ := shortcut_G_cap_walk_to_E_ext I M huV (hC_sub c₀ hc₀C') p hpnoC'
      have hqE_rem : ∀ z ∈ qE.support, z ∈ remVerts I i ∧ (z ∈ I.ports i → z ∈ Q) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := hpsupp z (hqE z hz).1
        exact ⟨⟨y, piece_walk_support_lt I i w hxu y hy, rfl⟩, hwQ y hy⟩
      obtain ⟨qP, hqP⟩ := lift_mark_walk_to_P_ann FS qE
        (fun z hz => Or.inr (Or.inl ⟨i, hrem, (hqE_rem z hz).1⟩))
      exact ⟨c₀, hc₀C', qP, Q, hQsub, hQcard, fun z hz => hqE_rem z (hqP ▸ hz)⟩
  rcases hm with hmC | ⟨i, hrem, hm_rem⟩ | ⟨idx, hidx_ne, hm_port, i, hrem, hmeets⟩
  · exact ⟨m, hmC, .nil, Or.inl ⟨hmC, rfl⟩⟩
  · obtain ⟨c₀, hc₀, q, Q, hQsub, hQcard, hq⟩ := hfrom_rem i hrem m hmV hm_rem
    exact ⟨c₀, hc₀, q, Or.inr ⟨i, hrem, Q, hQsub, hQcard, fun z hz _ => hq z hz⟩⟩
  · let c := M.R_M.cells[idx]
    have hex_w0 : ∃ w0 ∈ c.verts, w0 ∈ remVerts I i := by
      rcases hmeets with ⟨j, hj_e, hj_lt, f, hf⟩ | ⟨w0, hw0v, hw0r, _⟩
      · have hjm : j < I.M_graph.m :=
          (M.hRM_rend.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) j hj_e).1
        have h1v := (M.hRM_rend.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) j hj_e).2.1
        have he_eq : I.M_graph.edge ⟨j, hjm⟩ = I.J.edge ((mKeptEdgeList I)[j]'hj_lt) :=
          I.M_graph_edge_of_lt_kept ⟨j, hjm⟩ hj_lt
        have hf_eq := I.A_J.pieceEdge_eq i f
        have hvalid := (I.P_J i).valid _ (List.getElem_mem f.2)
        have hfst : (I.M_graph.edge ⟨j, hjm⟩).1 = I.A_J.emb i ((I.P_J i).graph.edge f).1 := by
          rw [he_eq, ← hf]; exact congrArg Prod.fst hf_eq
        exact ⟨(I.M_graph.edge ⟨j, hjm⟩).1, h1v, ((I.P_J i).graph.edge f).1, hvalid.1, hfst.symm⟩
      · exact ⟨w0, hw0v, hw0r⟩
    obtain ⟨w0, hw0_c, x0, hx0_lt, rfl⟩ := hex_w0
    have hex_port : ∃ x₁ ∈ c.ports, x₁ ∈ M.V_ext ∧ x₁ ∈ remVerts I i := by
      by_cases hw0_V : I.A_J.emb i x0 ∈ M.V_ext
      · exact ⟨I.A_J.emb i x0,
          M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) _ hw0_c ((M.hRM_nodes _).mpr hw0_V),
          hw0_V, x0, hx0_lt, rfl⟩
      · obtain ⟨h₀, hh₀_lt, hh₀_cH⟩ := remPiece_meets_cH I hrem
        obtain ⟨w⟩ := remPiece_connected I i hx0_lt hh₀_lt
        have hfind : ∀ (a b : ℕ) (r : (I.P_J i).graph.adj.Walk a b),
            a < (I.P_J i).graph.n → I.A_J.emb i b ∈ I.cH.verts →
            I.A_J.emb i a ∈ c.verts → I.A_J.emb i a ∉ M.V_ext →
            ∃ x₁ ∈ c.ports, x₁ ∈ M.V_ext ∧ x₁ ∈ remVerts I i := by
          intro a b r
          induction r with
          | nil =>
            intro _ ha_cH ha_c haV
            have hv_disj := M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx ⟨M.R_M.center, M.hRM_cyl.1⟩
              (fun h => hidx_ne (congrArg Fin.val h)) _ ha_c
              (by simpa [M.hRM_vortex.2.1] using ha_cH)
            exact (haV ((M.hRM_nodes _).mp hv_disj)).elim
          | @cons a b _ hab rest ihr =>
            intro ha_lt hb_cH ha_c haV
            have hb_lt : b < (I.P_J i).graph.n := ((I.P_J i).valid.adj_lt hab).2
            have hM_ab := remPiece_adj_in_M_graph I hrem hab
            rcases hM_ab with ⟨_, e, he, hj⟩
            obtain ⟨j, hj_lt, hje⟩ := List.mem_iff_getElem.mp he
            obtain ⟨idx', hj_idx', _⟩ := M.hRM_rend.2.2.2.2.2.2.2.2.1 j hj_lt
            obtain ⟨_, hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx'.2) j hj_idx'
            have hje' : I.M_graph.edge ⟨j, hj_lt⟩ = e := hje
            rw [hje'] at hv1 hv2
            have ha_in' : I.A_J.emb i a ∈ M.R_M.cells[idx'].verts := by
              rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩; exact h1 ▸ hv1; exact h2 ▸ hv2
            have hb_in' : I.A_J.emb i b ∈ M.R_M.cells[idx'].verts := by
              rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2 ▸ hv2; exact h1 ▸ hv1
            have hidx_eq : idx' = idx := by
              by_contra hne
              exact haV ((M.hRM_nodes _).mp
                (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx' idx hne _ ha_in' ha_c))
            have hb_c : I.A_J.emb i b ∈ c.verts := by simpa [c, hidx_eq] using hb_in'
            by_cases hbV : I.A_J.emb i b ∈ M.V_ext
            · exact ⟨I.A_J.emb i b,
                M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 c (List.getElem_mem idx.2) _ hb_c ((M.hRM_nodes _).mpr hbV),
                hbV, b, hb_lt, rfl⟩
            · exact ihr hb_lt hb_cH hb_c hbV
        exact hfind x0 h₀ w hx0_lt hh₀_cH hw0_c hw0_V
    obtain ⟨x₁, hx₁_port, hx₁_V, hx₁_rem⟩ := hex_port
    obtain ⟨c₀, hc₀, q, Q, hQsub, hQcard, hq⟩ := hfrom_rem i hrem x₁ hx₁_V hx₁_rem
    by_cases hmx₁ : m = x₁
    · subst hmx₁
      exact ⟨c₀, hc₀, q, Or.inr ⟨i, hrem, Q, hQsub, hQcard, fun z hz _ => hq z hz⟩⟩
    · have hE : M.E_ext.Adj m x₁ :=
        ⟨hmV, hx₁_V, M.hRM_ord_clique idx hidx_ne m hm_port x₁ hx₁_port hmx₁⟩
      have hP : FS.P_ann.adj.Adj m x₁ :=
        FS.hmark_edge_in_P_ann m x₁ hE (Or.inr (Or.inr (Or.inl ⟨i, hrem, hx₁_rem⟩)))
      refine ⟨c₀, hc₀, .cons hP q, Or.inr ⟨i, hrem, Q, hQsub, hQcard, fun z hz hzm => ?_⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact (hzm rfl).elim
      · exact hq z hz'

/-! ## Section 2: Adding chords in distinct inside faces and `FS.P_ann` break cuts -/

/-- Adding a single chord inside a non-`fD` face of a valid sphere `NodeMap` preserves validity,
Euler characteristic `2`, `AppearsAround fD D`, labels, `SameVertex`, existing graph adjacencies,
untouched `SameFace`, and adds the chord adjacency between `z1` and `z2`. -/
private theorem addChord_in_face {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {fD : Fin M.F} {D : List ℕ} (hfD : M.AppearsAround fD D)
    {z1 z2 : Fin M.F} {u v : ℕ}
    (hsf : M.SameFace z1 z2) (hnoD : ¬ M.SameFace fD z1)
    (h1 : M.lab z1 = some u) (h2 : M.lab z2 = some v) (huv : u ≠ v) :
    ∃ (M' : NodeMap) (emb : Fin M.F → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      M'.AppearsAround (emb fD) D ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ a b, M.SameVertex a b → M'.SameVertex (emb a) (emb b)) ∧
      (∀ a b, M.toMap.graph.Adj (Quot.mk M.vStep a) (Quot.mk M.vStep b) →
        M'.toMap.graph.Adj (Quot.mk M'.vStep (emb a)) (Quot.mk M'.vStep (emb b))) ∧
      M'.toMap.graph.Adj (Quot.mk M'.vStep (emb z1)) (Quot.mk M'.vStep (emb z2)) ∧
      (∀ z, ¬ M.SameFace z1 z → ∀ w, M'.SameFace (emb z) (emb w) ↔ M.SameFace z w) := by
  have hex_y : ∃ y : Fin M.F, M.SameFaceOrbit z1 y ∧ M.SameVertex y z2 ∧ M.lab y = some v ∧ z1 ≠ y := by
    rcases (hM.1.sameFace_iff_orbits (x := z1) (y := z2)).mp hsf with horb | horb0
    · exact ⟨z2, horb, M.sameVertex_refl z2, h2, fun h => huv (Option.some.inj (h1.symm.trans (h ▸ h2)))⟩
    · obtain ⟨k, hk⟩ := hM.1.sameFaceOrbit_t0_iff.mp horb0
      have horb1 : M.SameFaceOrbit z1 (M.t1 z2) := ⟨k + 1, by
        rw [Function.iterate_succ_apply', hk]; change M.t1 (M.t0 (M.t0 z2)) = M.t1 z2; rw [hM.1.t0_t0]⟩
      have hlab1 : M.lab (M.t1 z2) = some v := (hM.2.1 z2).1.trans h2
      exact ⟨M.t1 z2, horb1, (M.sameVertex_t1 z2).symm, hlab1,
        fun h => huv (Option.some.inj (h1.symm.trans (h ▸ hlab1)))⟩
  obtain ⟨y, hxy, hy_sv, hy_lab, hne⟩ := hex_y
  let M' := M.addEdge z1 y
  have hM'v : M'.IsValid := M.addEdge_isValid hM hxy hne
  have hM'χ : M'.eulerChar = 2 := (M.addEdge_eulerChar hM hxy hne).trans hχ
  have hlab_old : ∀ z : Fin M.F, M'.lab (M.oldFlag z) = M.lab z := fun z => by
    simp [M', Map.oldFlag, z.2]
  have hy_ne_tz : y ≠ M.t1 z1 := fun hEq => hM.1.not_sameFaceOrbit_t1 z1 (hEq ▸ hxy)
  have hty_ne_z1 : M.t1 y ≠ z1 := fun h => hy_ne_tz (by rw [← h, hM.1.t1_t1])
  have hty_ne_tz1 : M.t1 y ≠ M.t1 z1 := fun h => hne.symm (hM.1.t1_injective h)
  have hM'sv : ∀ a b : Fin M.F, M.SameVertex a b → M'.SameVertex (M.oldFlag a) (M.oldFlag b) := by
    have hstep_t1 : ∀ c : Fin M.F, M'.SameVertex (M.oldFlag c) (M.oldFlag (M.t1 c)) := fun c => by
      have hz1_sv : M'.SameVertex (M.oldFlag z1) (M.oldFlag (M.t1 z1)) := by
        have h1' : M'.t1 (M.oldFlag z1) = M.newFlag0 := by
          change (M.toMap.addEdge z1 y).t1 (M.oldFlag z1) = M.newFlag0
          simp [Map.addEdge, Map.oldFlag, z1.2]
        have h2' : M'.t2 M.newFlag0 = M.newFlag2 := M.toMap.extT2_new0
        have h3' : M'.t1 M.newFlag2 = M.oldFlag (M.t1 z1) := by
          change (M.toMap.addEdge z1 y).t1 M.newFlag2 = M.oldFlag (M.t1 z1)
          simp [Map.addEdge, Map.newFlag2]
        exact (h1' ▸ M'.sameVertex_t1 (M.oldFlag z1)).trans
          ((h2' ▸ M'.sameVertex_t2 M.newFlag0).trans (h3' ▸ M'.sameVertex_t1 M.newFlag2))
      have hy_sv' : M'.SameVertex (M.oldFlag y) (M.oldFlag (M.t1 y)) := by
        have h1' : M'.t1 (M.oldFlag y) = M.newFlag3 := by
          change (M.toMap.addEdge z1 y).t1 (M.oldFlag y) = M.newFlag3
          simp [Map.addEdge, Map.oldFlag, y.2, hne.symm, hy_ne_tz]
        have h2' : M'.t2 M.newFlag3 = M.newFlag1 := M.toMap.extT2_new3
        have h3' : M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) := by
          change (M.toMap.addEdge z1 y).t1 M.newFlag1 = M.oldFlag (M.t1 y)
          simp [Map.addEdge, Map.newFlag1]
        exact (h1' ▸ M'.sameVertex_t1 (M.oldFlag y)).trans
          ((h2' ▸ M'.sameVertex_t2 M.newFlag3).trans (h3' ▸ M'.sameVertex_t1 M.newFlag1))
      by_cases hcz : c = z1
      · rw [hcz]; exact hz1_sv
      · by_cases hctz : c = M.t1 z1
        · rw [hctz, hM.1.t1_t1]; exact hz1_sv.symm
        · by_cases hcy : c = y
          · rw [hcy]; exact hy_sv'
          · by_cases hcty : c = M.t1 y
            · rw [hcty, hM.1.t1_t1]; exact hy_sv'.symm
            · have ht1_eq : M'.t1 (M.oldFlag c) = M.oldFlag (M.t1 c) := by
                change (M.toMap.addEdge z1 y).t1 (M.oldFlag c) = M.oldFlag (M.t1 c)
                simp [Map.addEdge, Map.oldFlag, c.2, hcz, hctz, hcy, hcty]
              exact ht1_eq ▸ M'.sameVertex_t1 (M.oldFlag c)
    have hrun : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b →
        M'.SameVertex (M.oldFlag a) (M.oldFlag b) := by
      intro a b hg
      induction hg with
      | refl _ => exact M'.sameVertex_refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel x _ hxw =>
        rcases hxw with rfl | rfl
        · exact hstep_t1 x
        · have ht2_eq : M'.t2 (M.oldFlag x) = M.oldFlag (M.t2 x) := M.toMap.extT2_old x
          exact ht2_eq ▸ M'.sameVertex_t2 (M.oldFlag x)
    exact fun a b hab => hrun a b (Map.sameVertex_iff_eqvGen.mp hab)
  have hM'sv_iff : ∀ a b : Fin M.F, M'.SameVertex (M.oldFlag a) (M.oldFlag b) →
      M.SameVertex a b := by
    intro a b hab
    let proj : Fin M'.F → Quot M.vStep := fun z =>
      if h : z.1 < M.F then Quot.mk M.vStep ⟨z.1, h⟩
      else if z.1 = M.F ∨ z.1 = M.F + 2 then Quot.mk M.vStep z1
      else Quot.mk M.vStep y
    have hproj_old : ∀ w : Fin M.F, proj (M.oldFlag w) = Quot.mk M.vStep w := fun w => by
      simp [proj, Map.oldFlag, w.2]
    have hproj_n0 : proj M.newFlag0 = Quot.mk M.vStep z1 := by simp [proj, Map.newFlag0]
    have hproj_n1 : proj M.newFlag1 = Quot.mk M.vStep y := by simp [proj, Map.newFlag1]
    have hproj_n2 : proj M.newFlag2 = Quot.mk M.vStep z1 := by simp [proj, Map.newFlag2]
    have hproj_n3 : proj M.newFlag3 = Quot.mk M.vStep y := by simp [proj, Map.newFlag3]
    have hproj_step : ∀ x w : Fin M'.F, M'.vStep x w → proj x = proj w := by
      intro x w hxw
      rcases hxw with rfl | rfl
      · rcases M.cases_add4 x with ⟨c, rfl⟩ | rfl | rfl | rfl | rfl
        · rw [hproj_old c]
          by_cases hcz : c = z1
          · rw [hcz]
            have h1' : M'.t1 (M.oldFlag z1) = M.newFlag0 := by
              change (M.toMap.addEdge z1 y).t1 (M.oldFlag z1) = M.newFlag0
              simp [Map.addEdge, Map.oldFlag, z1.2]
            rw [h1', hproj_n0]
          · by_cases hctz : c = M.t1 z1
            · rw [hctz]
              have h1' : M'.t1 (M.oldFlag (M.t1 z1)) = M.newFlag2 := by
                change (M.toMap.addEdge z1 y).t1 (M.oldFlag (M.t1 z1)) = M.newFlag2
                simp [Map.addEdge, Map.oldFlag, (M.t1 z1).2, hM.1.t1_ne z1]
              rw [h1', hproj_n2]; exact (M.sameVertex_t1 z1).symm
            · by_cases hcy : c = y
              · rw [hcy]
                have h1' : M'.t1 (M.oldFlag y) = M.newFlag3 := by
                  change (M.toMap.addEdge z1 y).t1 (M.oldFlag y) = M.newFlag3
                  simp [Map.addEdge, Map.oldFlag, y.2, hne.symm, hy_ne_tz]
                rw [h1', hproj_n3]
              · by_cases hcty : c = M.t1 y
                · rw [hcty]
                  have h1' : M'.t1 (M.oldFlag (M.t1 y)) = M.newFlag1 := by
                    change (M.toMap.addEdge z1 y).t1 (M.oldFlag (M.t1 y)) = M.newFlag1
                    simp [Map.addEdge, Map.oldFlag, (M.t1 y).2, hty_ne_z1, hty_ne_tz1, hM.1.t1_ne y]
                  rw [h1', hproj_n1]; exact (M.sameVertex_t1 y).symm
                · have h1' : M'.t1 (M.oldFlag c) = M.oldFlag (M.t1 c) := by
                    change (M.toMap.addEdge z1 y).t1 (M.oldFlag c) = M.oldFlag (M.t1 c)
                    simp [Map.addEdge, Map.oldFlag, c.2, hcz, hctz, hcy, hcty]
                  rw [h1', hproj_old]; exact M.sameVertex_t1 c
        · have h1' : M'.t1 M.newFlag0 = M.oldFlag z1 := by
            change (M.toMap.addEdge z1 y).t1 M.newFlag0 = M.oldFlag z1
            simp [Map.addEdge, Map.newFlag0]
          rw [h1', hproj_n0, hproj_old]
        · have h1' : M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) := by
            change (M.toMap.addEdge z1 y).t1 M.newFlag1 = M.oldFlag (M.t1 y)
            simp [Map.addEdge, Map.newFlag1]
          rw [h1', hproj_n1, hproj_old]; exact M.sameVertex_t1 y
        · have h1' : M'.t1 M.newFlag2 = M.oldFlag (M.t1 z1) := by
            change (M.toMap.addEdge z1 y).t1 M.newFlag2 = M.oldFlag (M.t1 z1)
            simp [Map.addEdge, Map.newFlag2]
          rw [h1', hproj_n2, hproj_old]; exact M.sameVertex_t1 z1
        · have h1' : M'.t1 M.newFlag3 = M.oldFlag y := by
            change (M.toMap.addEdge z1 y).t1 M.newFlag3 = M.oldFlag y
            simp [Map.addEdge, Map.newFlag3]
          rw [h1', hproj_n3, hproj_old]
      · rcases M.cases_add4 x with ⟨c, rfl⟩ | rfl | rfl | rfl | rfl
        · have h2' : M'.t2 (M.oldFlag c) = M.oldFlag (M.t2 c) := M.toMap.extT2_old c
          rw [h2', hproj_old, hproj_old]; exact M.sameVertex_t2 c
        · have h2' : M'.t2 M.newFlag0 = M.newFlag2 := M.toMap.extT2_new0
          rw [h2', hproj_n0, hproj_n2]
        · have h2' : M'.t2 M.newFlag1 = M.newFlag3 := M.toMap.extT2_new1
          rw [h2', hproj_n1, hproj_n3]
        · have h2' : M'.t2 M.newFlag2 = M.newFlag0 := M.toMap.extT2_new2
          rw [h2', hproj_n2, hproj_n0]
        · have h2' : M'.t2 M.newFlag3 = M.newFlag1 := M.toMap.extT2_new3
          rw [h2', hproj_n3, hproj_n1]
    have hproj_eq : ∀ x w : Fin M'.F, Relation.EqvGen M'.vStep x w → proj x = proj w := by
      intro x w hg
      induction hg with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hr => exact hproj_step _ _ hr
    have hpe := hproj_eq _ _ (Map.sameVertex_iff_eqvGen.mp hab)
    rw [hproj_old a, hproj_old b] at hpe
    exact hpe
  have hne_sv_xy : ¬ M'.SameVertex (M.oldFlag z1) (M.oldFlag z2) := fun h => by
    have hsv := hM'sv_iff z1 z2 h
    exact huv (Option.some.inj (h1.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans h2)))
  have hM'adj_old : ∀ a b : Fin M.F,
      M.toMap.graph.Adj (Quot.mk M.vStep a) (Quot.mk M.vStep b) →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag a)) (Quot.mk M'.vStep (M.oldFlag b)) := by
    rintro a b ⟨hne_ab, f, hf⟩
    refine ⟨fun h => hne_ab (hM'sv_iff a b h), M.oldFlag f, ?_⟩
    have ht0 : M'.t0 (M.oldFlag f) = M.oldFlag (M.t0 f) := M.toMap.extT0_old f
    rw [ht0]
    rcases hf with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
    · exact Or.inl ⟨hM'sv f a hf1, hM'sv (M.t0 f) b hf2⟩
    · exact Or.inr ⟨hM'sv f b hf1, hM'sv (M.t0 f) a hf2⟩
  have hchord_adj : M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag z1)) (Quot.mk M'.vStep (M.oldFlag z2)) := by
    have h1' : M'.t1 (M.oldFlag z1) = M.newFlag0 := by
      change (M.toMap.addEdge z1 y).t1 (M.oldFlag z1) = M.newFlag0
      simp [Map.addEdge, Map.oldFlag, z1.2]
    have h2' : M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) := by
      change (M.toMap.addEdge z1 y).t1 M.newFlag1 = M.oldFlag (M.t1 y)
      simp [Map.addEdge, Map.newFlag1]
    have ht0' : M'.t0 M.newFlag0 = M.newFlag1 := M.toMap.extT0_new0
    refine ⟨hne_sv_xy, M.newFlag0, Or.inl ⟨(h1' ▸ M'.sameVertex_t1 (M.oldFlag z1)).symm, ?_⟩⟩
    rw [ht0']
    exact (h2' ▸ M'.sameVertex_t1 M.newFlag1).trans
      ((hM'sv (M.t1 y) y (M.sameVertex_t1 y).symm).trans (hM'sv y z2 hy_sv))
  refine ⟨M', M.oldFlag, hM'v, hM'χ,
    M.addEdge_appearsAround_untouched hM.1 hxy (fun h => hnoD h.symm) hfD,
    hlab_old, hM'sv, hM'adj_old, hchord_adj,
    fun z hz w => Map.addEdge_sameFace_untouched_iff hM.1 hxy hne hz w⟩

/-- Given an interval partition `(A, B)` of a duplicate-free list `D` with `4 ≤ D.length`,
there exist break indices `i₁, i₂ : Fin D.length` with `D[i₁] ∈ A`, `D[i₂] ∈ B`, `D[i₁] ≠ D[i₂]`,
such that every `a ∈ A \ {D[i₁]}` and `b ∈ B \ {D[i₂]}` cross `(D[i₁], D[i₂])` on `D`. -/
private theorem interval_partition_breaks {D : List ℕ} (hDnd : D.Nodup) (hD4 : 4 ≤ D.length)
    {A B : Finset ℕ} (hpart : IsIntervalPartition D A B) :
    ∃ (i₁ i₂ : Fin D.length),
      D[i₁] ∈ A ∧ D[i₂] ∈ B ∧ D[i₁] ≠ D[i₂] ∧
      ∀ a ∈ A, a ≠ D[i₁] → ∀ b ∈ B, b ≠ D[i₂] → Crosses D D[i₁] D[i₂] a b := by
  rcases hpart with ⟨⟨i0, len, hlen_le, hA_eq⟩, _, hAne, hBne, hdisj, hunion⟩
  have hLpos : 0 < D.length := by omega
  have hlen_pos : 0 < len := by
    by_contra h0
    have hl0 : len = 0 := by omega
    obtain ⟨a, ha⟩ := hAne
    have ha' : a ∈ (A : Set ℕ) := ha
    rw [hA_eq, hl0] at ha'
    obtain ⟨j, hj, _⟩ := ha'
    omega
  have hlen_lt : len < D.length := by
    by_contra hge
    have hle : len = D.length := by omega
    obtain ⟨b, hbB⟩ := hBne
    have hbD : b ∈ D := List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right A hbB)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hbD
    have hbA : D[k]'hk ∈ (A : Set ℕ) := by
      rw [hA_eq]
      refine ⟨(k + D.length - i0 % D.length) % D.length, by rw [hle]; exact Nat.mod_lt _ hLpos, ?_⟩
      have hidx : (i0 + (k + D.length - i0 % D.length) % D.length) % D.length = k := by
        rw [Nat.add_mod_mod]
        have hi0m : i0 % D.length < D.length := Nat.mod_lt _ hLpos
        have h1 : (i0 + (k + D.length - i0 % D.length)) % D.length =
            (i0 % D.length + (k + D.length - i0 % D.length)) % D.length := by
          rw [Nat.add_comm i0, Nat.add_comm (i0 % D.length), Nat.add_mod_mod]
        rw [h1, show i0 % D.length + (k + D.length - i0 % D.length) = k + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      rw [hidx, List.getD_eq_getElem _ _ hk]
    exact Finset.disjoint_left.mp hdisj hbA hbB
  let i₁ : Fin D.length := ⟨(i0 + (len - 1)) % D.length, Nat.mod_lt _ hLpos⟩
  let i₂ : Fin D.length := ⟨(i0 + (D.length - 1)) % D.length, Nat.mod_lt _ hLpos⟩
  have hmemA_iff : ∀ v, v ∈ A ↔ ∃ j < len, D[(i0 + j) % D.length]'(Nat.mod_lt _ hLpos) = v := by
    intro v
    change v ∈ (A : Set ℕ) ↔ _
    rw [hA_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, (List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, List.getD_eq_getElem _ _ (Nat.mod_lt _ hLpos)⟩
  have hb₁A : D[i₁] ∈ A := (hmemA_iff _).mpr ⟨len - 1, by omega, rfl⟩
  have hb₂notA : D[i₂] ∉ A := by
    intro hA
    obtain ⟨j, hj, hget⟩ := (hmemA_iff _).mp hA
    have hmod_eq := (List.Nodup.getElem_inj_iff hDnd).mp hget
    dsimp only [i₂] at hmod_eq
    have hi0m : i0 % D.length < D.length := Nat.mod_lt _ hLpos
    have hsub : ((i0 + j) % D.length + D.length - i0 % D.length) % D.length =
        ((i0 + (D.length - 1)) % D.length + D.length - i0 % D.length) % D.length := by
      rw [hmod_eq]
    have hshift : ∀ t < D.length, ((i0 + t) % D.length + D.length - i0 % D.length) % D.length = t := by
      intro t ht
      have hsum : ((i0 + t) % D.length + (D.length - i0 % D.length)) % D.length = t := by
        rw [Nat.mod_add_mod]
        have h1 : (i0 + t + (D.length - i0 % D.length)) % D.length =
            (i0 % D.length + t + (D.length - i0 % D.length)) % D.length := by
          rw [Nat.add_assoc i0, Nat.add_assoc (i0 % D.length),
            Nat.add_comm i0, Nat.add_comm (i0 % D.length), Nat.add_mod_mod]
        rw [h1, show i0 % D.length + t + (D.length - i0 % D.length) = t + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      have hge : i0 % D.length ≤ (i0 + t) % D.length + D.length := by omega
      have : (i0 + t) % D.length + D.length - i0 % D.length =
          (i0 + t) % D.length + (D.length - i0 % D.length) := by omega
      rw [this]; exact hsum
    rw [hshift j (by omega), hshift (D.length - 1) (by omega)] at hsub
    omega
  have hb₂B : D[i₂] ∈ B := by
    have hb₂D : D[i₂] ∈ A ∪ B := hunion.symm ▸ List.mem_toFinset.mpr (List.getElem_mem i₂.2)
    exact (Finset.mem_union.mp hb₂D).resolve_left hb₂notA
  have hb_ne : D[i₁] ≠ D[i₂] := fun h => Finset.disjoint_left.mp hdisj hb₁A (h ▸ hb₂B)
  refine ⟨i₁, i₂, hb₁A, hb₂B, hb_ne, fun a haA ha_ne b hbB hb_ne' => ?_⟩
  obtain ⟨ja, hja, rfl⟩ := (hmemA_iff a).mp haA
  have hja_lt : ja < len - 1 := by
    by_contra hge
    have hja_eq : ja = len - 1 := by omega
    exact ha_ne (by simp [i₁, hja_eq])
  have hbD : b ∈ D := List.mem_toFinset.mp (hunion ▸ Finset.mem_union_right A hbB)
  obtain ⟨kb, hkb, rfl⟩ := List.mem_iff_getElem.mp hbD
  let jb := (kb + D.length - i0 % D.length) % D.length
  have hjb_lt : jb < D.length := Nat.mod_lt _ hLpos
  have hkb_eq : (i0 + jb) % D.length = kb := by
    dsimp only [jb]; rw [Nat.add_mod_mod]
    have hi0m : i0 % D.length < D.length := Nat.mod_lt _ hLpos
    have h1 : (i0 + (kb + D.length - i0 % D.length)) % D.length =
        (i0 % D.length + (kb + D.length - i0 % D.length)) % D.length := by
      rw [Nat.add_comm i0, Nat.add_comm (i0 % D.length), Nat.add_mod_mod]
    rw [h1, show i0 % D.length + (kb + D.length - i0 % D.length) = kb + D.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hkb]
  have hjb_ge : len ≤ jb := by
    by_contra hlt
    have hbA : D[kb]'hkb ∈ A := (hmemA_iff _).mpr ⟨jb, by omega, by simp [hkb_eq]⟩
    exact Finset.disjoint_left.mp hdisj hbA hbB
  have hjb_lt_last : jb < D.length - 1 := by
    by_contra hge
    have hjb_eq : jb = D.length - 1 := by omega
    apply hb_ne'
    have : kb = i₂.1 := by rw [← hkb_eq, hjb_eq]
    simp [Fin.getElem_fin, this]
  -- Now `0 ≤ ja < len - 1 < jb < D.length - 1 < D.length`!
  have hidx_of_off : ∀ t (ht : t < D.length),
      D.idxOf (D[(i0 + t) % D.length]'(Nat.mod_lt _ hLpos)) = (t + i0 % D.length) % D.length := by
    intro t ht
    rw [List.Nodup.idxOf_getElem hDnd _ (Nat.mod_lt _ hLpos), Nat.add_comm i0 t, Nat.add_mod_mod]
  have hi₁_idx : D.idxOf D[i₁] = ((len - 1) + i0 % D.length) % D.length := hidx_of_off (len - 1) (by omega)
  have hi₂_idx : D.idxOf D[i₂] = ((D.length - 1) + i0 % D.length) % D.length := hidx_of_off (D.length - 1) (by omega)
  have ha_idx : D.idxOf (D[(i0 + ja) % D.length]'(Nat.mod_lt _ hLpos)) = (ja + i0 % D.length) % D.length :=
    hidx_of_off ja (by omega)
  have hb_idx : D.idxOf (D[kb]'hkb) = (jb + i0 % D.length) % D.length := by
    have h1 := hidx_of_off jb hjb_lt
    simpa [hkb_eq] using h1
  unfold Crosses
  right
  rw [hi₁_idx, hi₂_idx, ha_idx, hb_idx,
    cyclicBetween_add_mod (by omega : len - 1 < D.length) (by omega : D.length - 1 < D.length) hjb_lt,
    cyclicBetween_add_mod (by omega : D.length - 1 < D.length) (by omega : len - 1 < D.length) (by omega : ja < D.length)]
  unfold CyclicBetween
  constructor
  · have hlt1 : len - 1 < D.length - 1 := by omega
    simp only [hlt1, ↓reduceIte]; omega
  · have hnot : ¬ (D.length - 1 < len - 1) := by omega
    simp only [hnot, ↓reduceIte]; omega

/-- Lifting a walk in `FS.P_ann.adj` to a walk in `M'.toMap.graph` through any chord-extended
map `M'` of `FS.M_ann` staying inside `M'.labVert S`. -/
private theorem lift_P_ann_walk_to_map {I : LiftInput} {M : MixedCylinder I} (FS : AnnulusSplit I M)
    {M' : NodeMap} (hM' : M'.IsValid) (emb : Fin FS.M_ann.F → Fin M'.F)
    (hlab : ∀ z, M'.lab (emb z) = FS.M_ann.lab z)
    (hadj : ∀ a b, FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep a) (Quot.mk FS.M_ann.vStep b) →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (emb a)) (Quot.mk M'.vStep (emb b)))
    {u v : ℕ} (p : FS.P_ann.adj.Walk u v)
    {zu zv : Fin M'.F} (hzu : M'.lab zu = some u) (hzv : M'.lab zv = some v) :
    ∃ w : M'.toMap.graph.Walk (Quot.mk M'.vStep zu) (Quot.mk M'.vStep zv),
      ∀ q ∈ w.support, q ∈ M'.labVert {x | x ∈ p.support} := by
  induction p generalizing zu with
  | @nil a =>
    have hq_eq : Quot.mk M'.vStep zu = Quot.mk M'.vStep zv := hM'.2.2 zu zv a hzu hzv
    refine ⟨SimpleGraph.Walk.copy .nil rfl hq_eq, fun q hq => ?_⟩
    rw [SimpleGraph.Walk.support_copy] at hq
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    exact ⟨zu, hq.symm, a, by simp, hzu⟩
  | @cons a b _ hab rest ih =>
    obtain ⟨zf, hzf1, hzf2⟩ := FS.hP_ann_drawn a b hab
    have hne_ab : Quot.mk FS.M_ann.vStep zf ≠ Quot.mk FS.M_ann.vStep (FS.M_ann.t0 zf) := fun h =>
      hab.ne (Option.some.inj (hzf1.symm.trans ((FS.hMann_v.lab_eq_of_sameVertex h).trans hzf2)))
    have hMA : FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep zf) (Quot.mk FS.M_ann.vStep (FS.M_ann.t0 zf)) :=
      ⟨hne_ab, zf, Or.inl ⟨FS.M_ann.sameVertex_refl zf, FS.M_ann.sameVertex_refl (FS.M_ann.t0 zf)⟩⟩
    have hM'A : M'.toMap.graph.Adj (Quot.mk M'.vStep (emb zf)) (Quot.mk M'.vStep (emb (FS.M_ann.t0 zf))) :=
      hadj zf (FS.M_ann.t0 zf) hMA
    have hzu_eq : Quot.mk M'.vStep zu = Quot.mk M'.vStep (emb zf) :=
      hM'.2.2 zu (emb zf) a hzu ((hlab zf).trans hzf1)
    have hM'A' : M'.toMap.graph.Adj (Quot.mk M'.vStep zu) (Quot.mk M'.vStep (emb (FS.M_ann.t0 zf))) :=
      hzu_eq ▸ hM'A
    obtain ⟨w, hw⟩ := ih ((hlab (FS.M_ann.t0 zf)).trans hzf2) hzv
    refine ⟨.cons hM'A' w, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨zu, rfl, a, List.mem_cons_self .., hzu⟩
    · obtain ⟨z, hqz, x, hx, hzx⟩ := hw q hq'
      exact ⟨z, hqz, x, List.mem_cons_of_mem a hx, hzx⟩

/-- **Annulus break-route cut:** For any interval partition `(A, B)` of `D`,
the break society vertices `b₁ ∈ A, b₂ ∈ B` together with their routes `q₁, q₂` to `I.C` separate
`A` and `B` in `FS.P_ann`. -/
private theorem annulus_break_cut (I : LiftInput) (M : MixedCylinder I) (FS : AnnulusSplit I M)
    {A B : Finset ℕ} (hpart : IsIntervalPartition FS.D A B) :
    ∃ (b₁ b₂ m₁ m₂ c₁ c₂ : ℕ)
      (q₁ : FS.P_ann.adj.Walk m₁ c₁) (q₂ : FS.P_ann.adj.Walk m₂ c₂),
      b₁ ∈ A ∧ b₂ ∈ B ∧ c₁ ∈ I.C ∧ c₂ ∈ I.C ∧
      ((m₁ ∈ I.C ∧ q₁.support = [m₁]) ∨
        ∃ (i₁ : Fin I.k) (_ : ¬ I.IsExteriorPiece i₁) (Q₁ : Finset ℕ),
          Q₁ ⊆ I.ports i₁ ∧ Q₁.card ≤ 2 ∧
          ∀ z ∈ q₁.support, z ≠ m₁ → z ∈ remVerts I i₁ ∧ (z ∈ I.ports i₁ → z ∈ Q₁)) ∧
      ((m₂ ∈ I.C ∧ q₂.support = [m₂]) ∨
        ∃ (i₂ : Fin I.k) (_ : ¬ I.IsExteriorPiece i₂) (Q₂ : Finset ℕ),
          Q₂ ⊆ I.ports i₂ ∧ Q₂.card ≤ 2 ∧
          ∀ z ∈ q₂.support, z ≠ m₂ → z ∈ remVerts I i₂ ∧ (z ∈ I.ports i₂ → z ∈ Q₂)) ∧
      FS.P_ann.SeparatesComponents A B
        (({b₁, b₂} : Finset ℕ) ∪ q₁.support.toFinset ∪ q₂.support.toFinset) := by
  classical
  obtain ⟨i₁, i₂, hb₁A, hb₂B, hb_ne, hcross⟩ := interval_partition_breaks FS.hD_nodup FS.hD4 hpart
  let b₁ := FS.D[i₁]
  let b₂ := FS.D[i₂]
  obtain ⟨zb₁, zm₁, m₁, hsf1, hnoD1, hlb1, hlm1, hm₁⟩ := FS.hbreak_mark i₁
  obtain ⟨zb₂, zm₂, m₂, hsf2, hnoD2, hlb2, hlm2, hm₂⟩ := FS.hbreak_mark i₂
  have hm₁V : m₁ ∈ M.V_ext := FS.hV_in_sub ((FS.hMann_nodes m₁).mp ⟨zm₁, hlm1⟩)
  have hm₂V : m₂ ∈ M.V_ext := FS.hV_in_sub ((FS.hMann_nodes m₂).mp ⟨zm₂, hlm2⟩)
  obtain ⟨c₁, hc₁, q₁, hq₁⟩ := route_from_mark_to_C I M FS hm₁V hm₁
  obtain ⟨c₂, hc₂, q₂, hq₂⟩ := route_from_mark_to_C I M FS hm₂V hm₂
  let S_ann : Finset ℕ := ({b₁, b₂} : Finset ℕ) ∪ q₁.support.toFinset ∪ q₂.support.toFinset
  have hS_sub : S_ann ⊆ Finset.range FS.P_ann.n := by
    intro v hv
    rw [Finset.mem_range, FS.hP_ann_n]
    have hvM : v ∈ M.V_ext := by
      simp only [S_ann, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hv
      rcases hv with ((rfl | rfl) | hv1) | hv2
      · exact FS.hD_sub _ (List.getElem_mem i₁.2)
      · exact FS.hD_sub _ (List.getElem_mem i₂.2)
      · cases q₁ with
        | nil => simp at hv1; exact hv1 ▸ hm₁V
        | cons hadj _ =>
          have hsupp : ∀ {x y : ℕ} (qq : FS.P_ann.adj.Walk x y), x ∈ M.V_ext →
              ∀ t ∈ qq.support, t ∈ M.V_ext := fun qq hx => by
            induction qq with
            | nil => intro t ht; simp at ht; exact ht ▸ hx
            | cons h' _ ih =>
              intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
              · exact hx
              · exact ih (FS.hV_in_sub (FS.hP_ann_verts _ _ h').2) t ht'
          exact hsupp (.cons hadj _) hm₁V v hv1
      · cases q₂ with
        | nil => simp at hv2; exact hv2 ▸ hm₂V
        | cons hadj _ =>
          have hsupp : ∀ {x y : ℕ} (qq : FS.P_ann.adj.Walk x y), x ∈ M.V_ext →
              ∀ t ∈ qq.support, t ∈ M.V_ext := fun qq hx => by
            induction qq with
            | nil => intro t ht; simp at ht; exact ht ▸ hx
            | cons h' _ ih =>
              intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
              · exact hx
              · exact ih (FS.hV_in_sub (FS.hP_ann_verts _ _ h').2) t ht'
          exact hsupp (.cons hadj _) hm₂V v hv2
    exact M.hRM_rend.2.2.1 v ((M.hRM_nodes v).mpr hvM)
  -- Helper: get a flag on `f_C_ann` carrying any `c ∈ I.C`.
  have hflag_C : ∀ c ∈ I.C, ∃ zc : Fin FS.M_ann.F, FS.M_ann.SameFace FS.f_C_ann zc ∧ FS.M_ann.lab zc = some c := by
    intro c hc
    obtain ⟨r, hfr, pos, _, _, hrlab⟩ := FS.hf_C_ann_app
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨FS.M_ann.faceStep^[pos ⟨k, hk⟩] r, hfr.trans (FS.M_ann.sameFace_faceStep_iterate r _), hrlab ⟨k, hk⟩⟩
  obtain ⟨zc₁, hzc₁_sf, hzc₁_lab⟩ := hflag_C c₁ hc₁
  obtain ⟨zc₂, hzc₂_sf, hzc₂_lab⟩ := hflag_C c₂ hc₂
  -- Helper: once we have a chord-extended valid sphere `M'` with `emb`, `M'.AppearsAround (emb f_D_ann) D`,
  -- `K₁ := M'.labVert (S_ann : Set ℕ)` connected between `emb zb₁` and `emb zb₂` (actually: just a walk
  -- inside `M'.labVert (S_ann : Set ℕ)` from `emb zb₁` to `emb zb₂`!), then NO `FS.P_ann`-walk avoids `S_ann`!
  have hno_walk_of_conn : ∀ (M' : NodeMap) (emb : Fin FS.M_ann.F → Fin M'.F),
      M'.IsValid → M'.eulerChar = 2 →
      M'.AppearsAround (emb FS.f_D_ann) FS.D →
      (∀ z, M'.lab (emb z) = FS.M_ann.lab z) →
      (∀ a b, FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep a) (Quot.mk FS.M_ann.vStep b) →
        M'.toMap.graph.Adj (Quot.mk M'.vStep (emb a)) (Quot.mk M'.vStep (emb b))) →
      (∃ w₁ : M'.toMap.graph.Walk (Quot.mk M'.vStep (emb zb₁)) (Quot.mk M'.vStep (emb zb₂)),
        ∀ q ∈ w₁.support, q ∈ M'.labVert (S_ann : Set ℕ)) →
      FS.P_ann.SeparatesComponents A B S_ann := by
    intro M' emb hM'v hM'χ hfD' hlab' hadj' ⟨w₁, hw₁⟩
    refine ⟨hS_sub, fun a ha ha_lt b hb hb_lt hreach => ?_⟩
    have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
    have haS : a ∉ S_ann := (Finset.mem_sdiff.mp ha).2
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
    have hbS : b ∉ S_ann := (Finset.mem_sdiff.mp hb).2
    have ha_ne : a ≠ b₁ := fun h => haS (h ▸ by simp [S_ann])
    have hb_ne' : b ≠ b₂ := fun h => hbS (h ▸ by simp [S_ann])
    obtain ⟨p_ind⟩ := hreach
    let p : FS.P_ann.adj.Walk a b := p_ind.map (SimpleGraph.Embedding.induce _).toHom
    have hp_off : ∀ x ∈ p.support, x ∉ S_ann := by
      intro x hx
      obtain ⟨⟨v, _, hvS⟩, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p_ind ▸ hx)
      exact hvS
    have haD : a ∈ FS.D := List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B haA)
    have hbD : b ∈ FS.D := List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hbB)
    obtain ⟨za, hza⟩ := (FS.hMann_nodes a).mpr ((FS.hV_inter a).mpr haD).2
    obtain ⟨zb, hzb⟩ := (FS.hMann_nodes b).mpr ((FS.hV_inter b).mpr hbD).2
    obtain ⟨w₂, hw₂⟩ := lift_P_ann_walk_to_map FS hM'v emb hlab' hadj' p
      ((hlab' za).trans hza) ((hlab' zb).trans hzb)
    let K₁ : Set (Quot M'.vStep) := {q | q ∈ w₁.support}
    let K₂ : Set (Quot M'.vStep) := {q | q ∈ w₂.support}
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have h1' : q ∈ M'.labVert (S_ann : Set ℕ) := hw₁ q hq1
      have h2' : q ∈ M'.labVert {x | x ∈ p.support} := hw₂ q hq2
      have hd := NodeMap.IsValid.disjoint_labVert hM'v
        (show Disjoint (S_ann : Set ℕ) {x | x ∈ p.support} from
          Set.disjoint_left.mpr fun x hxS hxp => hp_off x hxp hxS)
      exact Set.disjoint_left.mp hd h1' h2'
    have hwalk_conn : ∀ {u0 v0 : Quot M'.vStep} (ww : M'.toMap.graph.Walk u0 v0),
        ∀ x ∈ ww.support, ∀ y ∈ ww.support, ∃ r : M'.toMap.graph.Walk x y, ∀ z ∈ r.support, z ∈ ww.support := by
      intro u0 v0 ww x hx y hy
      let p1 := (ww.takeUntil x hx).reverse
      let p2 := ww.takeUntil y hy
      refine ⟨p1.append p2, fun z hz => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff p1 p2).mp hz with h | h
      · exact SimpleGraph.Walk.support_takeUntil_subset_support ww hx (by simpa [p1] using h)
      · exact SimpleGraph.Walk.support_takeUntil_subset_support ww hy h
    have hK₁_conn : ∀ x ∈ K₁, ∀ y ∈ K₁, ∃ r : M'.toMap.graph.Walk x y, ∀ z ∈ r.support, z ∈ K₁ :=
      hwalk_conn w₁
    have hK₂_conn : ∀ x ∈ K₂, ∀ y ∈ K₂, ∃ r : M'.toMap.graph.Walk x y, ∀ z ∈ r.support, z ∈ K₂ :=
      hwalk_conn w₂
    exact NodeMap.no_alternating_contacts_crosses hM'v hM'χ hfD' hK_disj hK₁_conn hK₂_conn
      (List.getElem_mem i₁.2) (List.getElem_mem i₂.2) haD hbD hb_ne
      (fun z hz => by
        have hEq : Quot.mk M'.vStep z = Quot.mk M'.vStep (emb zb₁) :=
          hM'v.2.2 z (emb zb₁) b₁ hz ((hlab' zb₁).trans hlb1)
        exact hEq ▸ SimpleGraph.Walk.start_mem_support w₁)
      (fun z hz => by
        have hEq : Quot.mk M'.vStep z = Quot.mk M'.vStep (emb zb₂) :=
          hM'v.2.2 z (emb zb₂) b₂ hz ((hlab' zb₂).trans hlb2)
        exact hEq ▸ SimpleGraph.Walk.end_mem_support w₁)
      (fun z hz => by
        have hEq : Quot.mk M'.vStep z = Quot.mk M'.vStep (emb za) :=
          hM'v.2.2 z (emb za) a hz ((hlab' za).trans hza)
        exact hEq ▸ SimpleGraph.Walk.start_mem_support w₂)
      (fun z hz => by
        have hEq : Quot.mk M'.vStep z = Quot.mk M'.vStep (emb zb) :=
          hM'v.2.2 z (emb zb) b hz ((hlab' zb).trans hzb)
        exact hEq ▸ SimpleGraph.Walk.end_mem_support w₂)
      (hcross a haA ha_ne b hbB hb_ne')
  -- Helper: optional chord inside a face (0 chords if `u = v`, 1 chord via `addChord_in_face` if `u ≠ v`)!
  have hopt_chord : ∀ {M0 : NodeMap} (hM0v : M0.IsValid) (hM0χ : M0.eulerChar = 2)
      {fD0 : Fin M0.F} (hfD0 : M0.AppearsAround fD0 FS.D)
      {z1 z2 : Fin M0.F} {u v : ℕ},
      M0.SameFace z1 z2 → ¬ M0.SameFace fD0 z1 →
      M0.lab z1 = some u → M0.lab z2 = some v →
      ∃ (M1 : NodeMap) (emb : Fin M0.F → Fin M1.F),
        M1.IsValid ∧ M1.eulerChar = 2 ∧ M1.AppearsAround (emb fD0) FS.D ∧
        (∀ z, M1.lab (emb z) = M0.lab z) ∧
        (∀ a b, M0.toMap.graph.Adj (Quot.mk M0.vStep a) (Quot.mk M0.vStep b) →
          M1.toMap.graph.Adj (Quot.mk M1.vStep (emb a)) (Quot.mk M1.vStep (emb b))) ∧
        (∃ w : M1.toMap.graph.Walk (Quot.mk M1.vStep (emb z1)) (Quot.mk M1.vStep (emb z2)),
          ∀ q ∈ w.support, q ∈ M1.labVert ({u, v} : Set ℕ)) ∧
        (∀ z, ¬ M0.SameFace z1 z → ∀ w, M1.SameFace (emb z) (emb w) ↔ M0.SameFace z w) := by
    intro M0 hM0v hM0χ fD0 hfD0 z1 z2 u v hsf hnoD h1 h2
    by_cases huv : u = v
    · subst huv
      have hq : Quot.mk M0.vStep z1 = Quot.mk M0.vStep z2 := hM0v.2.2 z1 z2 u h1 h2
      refine ⟨M0, id, hM0v, hM0χ, hfD0, fun _ => rfl, fun _ _ h => h,
        ⟨SimpleGraph.Walk.copy .nil rfl hq, fun q hq' => ?_⟩, fun _ _ _ => Iff.rfl⟩
      rw [SimpleGraph.Walk.support_copy] at hq'
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
      exact ⟨z1, hq'.symm, u, by simp, h1⟩
    · obtain ⟨M1, emb, h1v, h1χ, hfD1, hlab1, _, hadj1, hchord1, hsf1⟩ :=
        addChord_in_face hM0v hM0χ hfD0 hsf hnoD h1 h2 huv
      refine ⟨M1, emb, h1v, h1χ, hfD1, hlab1, hadj1, ⟨.cons hchord1 .nil, fun q hq => ?_⟩, hsf1⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨emb z1, rfl, u, by simp, (hlab1 z1).trans h1⟩
      · exact ⟨emb z2, rfl, v, by simp, (hlab1 z2).trans h2⟩
  -- Apply `hopt_chord` directly and build the final walk in the final `M'`!
  have hsep : FS.P_ann.SeparatesComponents A B S_ann := by
    by_cases hsf12 : FS.M_ann.SameFace zb₁ zb₂
    · -- Case 1: `zb₁` and `zb₂` lie on the SAME inside face! One chord connects `b₁` to `b₂`!
      obtain ⟨M1, emb1, h1v, h1χ, hfD1, hlab1, hadj1, ⟨w12, hw12⟩, _⟩ :=
        hopt_chord FS.hMann_v FS.hMann_χ FS.hf_D_ann_app hsf12 hnoD1 hlb1 hlb2
      refine hno_walk_of_conn M1 emb1 h1v h1χ hfD1 hlab1 hadj1 ⟨w12, fun q hq => ?_⟩
      obtain ⟨z, hqz, x, hx, hzx⟩ := hw12 q hq
      refine ⟨z, hqz, x, ?_, hzx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
    · -- Case 2: `zb₁` and `zb₂` lie on DISTINCT inside faces!
      by_cases hsf1C : FS.M_ann.SameFace zb₁ FS.f_C_ann
      · -- Subcase 2a: `zb₁` is on `f_C_ann` (and `zb₂` is NOT on `f_C_ann`):
        -- Step 1: optional chord `(zb₁, zc₂)` in `f_C_ann`; Step 2: optional chord `(zb₂, zm₂)` in `zb₂`'s face!
        have hsf_b1_c2 : FS.M_ann.SameFace zb₁ zc₂ := hsf1C.trans hzc₂_sf
        have hnot12' : ¬ FS.M_ann.SameFace zb₁ zb₂ := hsf12
        obtain ⟨M1, emb1, h1v, h1χ, hfD1, hlab1, hadj1, ⟨w1, hw1⟩, hsf1_unt⟩ :=
          hopt_chord FS.hMann_v FS.hMann_χ FS.hf_D_ann_app hsf_b1_c2 hnoD1 hlb1 hzc₂_lab
        have hnoD2_1 : ¬ M1.SameFace (emb1 FS.f_D_ann) (emb1 zb₂) := fun h =>
          hnoD2 ((hsf1_unt zb₂ hnot12' FS.f_D_ann).mp h.symm).symm
        have hsf2_1 : M1.SameFace (emb1 zb₂) (emb1 zm₂) := (hsf1_unt zb₂ hnot12' zm₂).mpr hsf2
        by_cases hbm2 : b₂ = m₂
        · -- 0 chords needed in step 2; `M1` is the final map!
          obtain ⟨wq2, hwq2⟩ := lift_P_ann_walk_to_map FS h1v emb1 hlab1 hadj1 q₂
            ((hlab1 zm₂).trans hlm2) ((hlab1 zc₂).trans hzc₂_lab)
          have hq_b2m2 : Quot.mk M1.vStep (emb1 zm₂) = Quot.mk M1.vStep (emb1 zb₂) :=
            h1v.2.2 _ _ b₂ ((hlab1 zm₂).trans (hbm2 ▸ hlm2)) ((hlab1 zb₂).trans hlb2)
          let w_all := w1.append (wq2.reverse.copy rfl hq_b2m2)
          refine hno_walk_of_conn M1 emb1 h1v h1χ hfD1 hlab1 hadj1 ⟨w_all, fun q hq => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w1 _).mp hq with h | h
          · obtain ⟨z, hqz, x, hx, hzx⟩ := hw1 q h
            refine ⟨z, hqz, x, ?_, hzx⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
            · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₂)))
          · have h' : q ∈ wq2.support := by
              rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
              exact h
            obtain ⟨z, hqz, x, hx, hzx⟩ := hwq2 q h'
            exact ⟨z, hqz, x, Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hx)), hzx⟩
        · -- 1 chord `(emb1 zb₂, emb1 zm₂)` in step 2!
          obtain ⟨M2, emb2, h2v, h2χ, hfD2, hlab2, hsv2, hadj2, hch2, _⟩ :=
            addChord_in_face h1v h1χ hfD1 hsf2_1 hnoD2_1
              ((hlab1 zb₂).trans hlb2) ((hlab1 zm₂).trans hlm2) hbm2
          have hlab12 : ∀ z, M2.lab (emb2 (emb1 z)) = FS.M_ann.lab z := fun z => (hlab2 _).trans (hlab1 z)
          have hadj12 : ∀ a b, FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep a) (Quot.mk FS.M_ann.vStep b) →
              M2.toMap.graph.Adj (Quot.mk M2.vStep (emb2 (emb1 a))) (Quot.mk M2.vStep (emb2 (emb1 b))) :=
            fun a b h => hadj2 _ _ (hadj1 a b h)
          obtain ⟨wq2, hwq2⟩ := lift_P_ann_walk_to_map FS h2v (emb2 ∘ emb1) hlab12 hadj12 q₂
            ((hlab12 zm₂).trans hlm2) ((hlab12 zc₂).trans hzc₂_lab)
          have hw1_2 : ∃ w1' : M2.toMap.graph.Walk (Quot.mk M2.vStep (emb2 (emb1 zb₁))) (Quot.mk M2.vStep (emb2 (emb1 zc₂))),
              ∀ q ∈ w1'.support, q ∈ M2.labVert (S_ann : Set ℕ) := by
            by_cases hbc : b₁ = c₂
            · have hq : Quot.mk M2.vStep (emb2 (emb1 zb₁)) = Quot.mk M2.vStep (emb2 (emb1 zc₂)) :=
                h2v.2.2 _ _ b₁ ((hlab12 zb₁).trans hlb1) ((hlab12 zc₂).trans (hbc ▸ hzc₂_lab))
              refine ⟨SimpleGraph.Walk.copy .nil rfl hq, fun q hq' => ?_⟩
              rw [SimpleGraph.Walk.support_copy] at hq'
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              exact ⟨emb2 (emb1 zb₁), hq'.symm, b₁, Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂]), (hlab12 zb₁).trans hlb1⟩
            · let fQ : Quot M1.vStep → Quot M2.vStep :=
                Quot.lift (fun z => Quot.mk M2.vStep (emb2 z)) (fun a b h => hsv2 a b (Quot.sound h))
              have hfQ_adj : ∀ q1 q2, M1.toMap.graph.Adj q1 q2 → M2.toMap.graph.Adj (fQ q1) (fQ q2) := by
                intro q1 q2 hq
                obtain ⟨a1, rfl⟩ := Quot.exists_rep q1
                obtain ⟨a2, rfl⟩ := Quot.exists_rep q2
                exact hadj2 a1 a2 hq
              let hom : M1.toMap.graph →g M2.toMap.graph := ⟨fQ, fun {a b} h => hfQ_adj a b h⟩
              refine ⟨w1.map hom, fun q hq => ?_⟩
              rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
              obtain ⟨q0, hq0, rfl⟩ := hq
              obtain ⟨z, hqz, x, hx, hzx⟩ := hw1 q0 hq0
              have hfz : fQ q0 = Quot.mk M2.vStep (emb2 z) := by rw [← hqz]
              refine ⟨emb2 z, hfz.symm, x, ?_, (hlab2 z).trans hzx⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
              · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                  (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₂)))
          obtain ⟨w1', hw1'⟩ := hw1_2
          let w_all := w1'.append (wq2.reverse.append (.cons hch2.symm .nil))
          refine hno_walk_of_conn M2 (emb2 ∘ emb1) h2v h2χ hfD2 hlab12 hadj12 ⟨w_all, fun q hq => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w1' _).mp hq with h | h
          · exact hw1' q h
          · rcases (SimpleGraph.Walk.mem_support_append_iff wq2.reverse _).mp h with h2 | h3
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
              obtain ⟨z, hqz, x, hx, hzx⟩ := hwq2 q h2
              exact ⟨z, hqz, x, Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hx)), hzx⟩
            · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl
              · exact ⟨emb2 (emb1 zm₂), rfl, m₂,
                  Finset.mem_coe.mpr (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q₂))),
                  (hlab12 zm₂).trans hlm2⟩
              · exact ⟨emb2 (emb1 zb₂), rfl, b₂, Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂]), (hlab12 zb₂).trans hlb2⟩
      · by_cases hsf2C : FS.M_ann.SameFace zb₂ FS.f_C_ann
        · -- Subcase 2b: `zb₂` is on `f_C_ann` (and `zb₁` is NOT on `f_C_ann`): symmetric to 2a!
          have hsf_b2_c1 : FS.M_ann.SameFace zb₂ zc₁ := hsf2C.trans hzc₁_sf
          have hnot21 : ¬ FS.M_ann.SameFace zb₂ zb₁ := fun h => hsf12 h.symm
          obtain ⟨M1, emb1, h1v, h1χ, hfD1, hlab1, hadj1, ⟨w2, hw2⟩, hsf2_unt⟩ :=
            hopt_chord FS.hMann_v FS.hMann_χ FS.hf_D_ann_app hsf_b2_c1 hnoD2 hlb2 hzc₁_lab
          have hnoD1_1 : ¬ M1.SameFace (emb1 FS.f_D_ann) (emb1 zb₁) := fun h =>
            hnoD1 ((hsf2_unt zb₁ hnot21 FS.f_D_ann).mp h.symm).symm
          have hsf1_1 : M1.SameFace (emb1 zb₁) (emb1 zm₁) := (hsf2_unt zb₁ hnot21 zm₁).mpr hsf1
          by_cases hbm1 : b₁ = m₁
          · obtain ⟨wq1, hwq1⟩ := lift_P_ann_walk_to_map FS h1v emb1 hlab1 hadj1 q₁
              ((hlab1 zm₁).trans hlm1) ((hlab1 zc₁).trans hzc₁_lab)
            have hq_b1m1 : Quot.mk M1.vStep (emb1 zb₁) = Quot.mk M1.vStep (emb1 zm₁) :=
              h1v.2.2 _ _ b₁ ((hlab1 zb₁).trans hlb1) ((hlab1 zm₁).trans (hbm1 ▸ hlm1))
            let w_all := (wq1.copy hq_b1m1.symm rfl).append w2.reverse
            refine hno_walk_of_conn M1 emb1 h1v h1χ hfD1 hlab1 hadj1 ⟨w_all, fun q hq => ?_⟩
            rcases (SimpleGraph.Walk.mem_support_append_iff _ w2.reverse).mp hq with h | h
            · rw [SimpleGraph.Walk.support_copy] at h
              obtain ⟨z, hqz, x, hx, hzx⟩ := hwq1 q h
              exact ⟨z, hqz, x, Finset.mem_coe.mpr
                (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))), hzx⟩
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
              obtain ⟨z, hqz, x, hx, hzx⟩ := hw2 q h
              refine ⟨z, hqz, x, ?_, hzx⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
              · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
                  (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₁))))
          · obtain ⟨M2, emb2, h2v, h2χ, hfD2, hlab2, hsv2, hadj2, hch1, _⟩ :=
              addChord_in_face h1v h1χ hfD1 hsf1_1 hnoD1_1
                ((hlab1 zb₁).trans hlb1) ((hlab1 zm₁).trans hlm1) hbm1
            have hlab12 : ∀ z, M2.lab (emb2 (emb1 z)) = FS.M_ann.lab z := fun z => (hlab2 _).trans (hlab1 z)
            have hadj12 : ∀ a b, FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep a) (Quot.mk FS.M_ann.vStep b) →
                M2.toMap.graph.Adj (Quot.mk M2.vStep (emb2 (emb1 a))) (Quot.mk M2.vStep (emb2 (emb1 b))) :=
              fun a b h => hadj2 _ _ (hadj1 a b h)
            obtain ⟨wq1, hwq1⟩ := lift_P_ann_walk_to_map FS h2v (emb2 ∘ emb1) hlab12 hadj12 q₁
              ((hlab12 zm₁).trans hlm1) ((hlab12 zc₁).trans hzc₁_lab)
            let fQ : Quot M1.vStep → Quot M2.vStep :=
              Quot.lift (fun z => Quot.mk M2.vStep (emb2 z)) (fun a b h => hsv2 a b (Quot.sound h))
            have hfQ_adj : ∀ q1 q2, M1.toMap.graph.Adj q1 q2 → M2.toMap.graph.Adj (fQ q1) (fQ q2) := by
              intro q1 q2 hq; obtain ⟨a1, rfl⟩ := Quot.exists_rep q1; obtain ⟨a2, rfl⟩ := Quot.exists_rep q2
              exact hadj2 a1 a2 hq
            let w2' := w2.map (⟨fQ, fun {a b} h => hfQ_adj a b h⟩ : M1.toMap.graph →g M2.toMap.graph)
            let w_all := SimpleGraph.Walk.cons hch1 (wq1.append w2'.reverse)
            refine hno_walk_of_conn M2 (emb2 ∘ emb1) h2v h2χ hfD2 hlab12 hadj12 ⟨w_all, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | h1
            · exact ⟨emb2 (emb1 zb₁), rfl, b₁, Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂]), (hlab12 zb₁).trans hlb1⟩
            · rcases (SimpleGraph.Walk.mem_support_append_iff wq1 w2'.reverse).mp h1 with h2 | h3
              · obtain ⟨z, hqz, x, hx, hzx⟩ := hwq1 q h2
                exact ⟨z, hqz, x, Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))), hzx⟩
              · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_map,
                  List.mem_map] at h3
                obtain ⟨q0, hq0, rfl⟩ := h3
                obtain ⟨z, hqz, x, hx, hzx⟩ := hw2 q0 hq0
                have hfz : fQ q0 = Quot.mk M2.vStep (emb2 z) := by rw [← hqz]
                refine ⟨emb2 z, hfz.symm, x, ?_, (hlab2 z).trans hzx⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
                · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₁))))
        · -- Subcase 2c: `zb₁`, `zb₂`, `f_C_ann` are ALL pairwise on distinct faces off `f_D_ann`!
          -- Add optional chords in `F₁` (`zb₁-zm₁`), `F₂` (`zb₂-zm₂`), and `F_C` (`zc₁-zc₂`)!
          have hopt2 : ∀ {M0 : NodeMap} (hM0v : M0.IsValid) (hM0χ : M0.eulerChar = 2)
              {fD0 : Fin M0.F} (hfD0 : M0.AppearsAround fD0 FS.D)
              {z1 z2 : Fin M0.F} {u v : ℕ},
              M0.SameFace z1 z2 → ¬ M0.SameFace fD0 z1 →
              M0.lab z1 = some u → M0.lab z2 = some v →
              ∃ (M1 : NodeMap) (emb : Fin M0.F → Fin M1.F),
                M1.IsValid ∧ M1.eulerChar = 2 ∧ M1.AppearsAround (emb fD0) FS.D ∧
                (∀ z, M1.lab (emb z) = M0.lab z) ∧
                (∀ a b, M0.SameVertex a b → M1.SameVertex (emb a) (emb b)) ∧
                (∀ a b, M0.toMap.graph.Adj (Quot.mk M0.vStep a) (Quot.mk M0.vStep b) →
                  M1.toMap.graph.Adj (Quot.mk M1.vStep (emb a)) (Quot.mk M1.vStep (emb b))) ∧
                (∃ w : M1.toMap.graph.Walk (Quot.mk M1.vStep (emb z1)) (Quot.mk M1.vStep (emb z2)),
                  ∀ q ∈ w.support, q ∈ M1.labVert ({u, v} : Set ℕ)) ∧
                (∀ z, ¬ M0.SameFace z1 z → ∀ w, M1.SameFace (emb z) (emb w) ↔ M0.SameFace z w) := by
            intro M0 hM0v hM0χ fD0 hfD0 z1 z2 u v hsf hnoD h1 h2
            by_cases huv : u = v
            · subst huv
              have hq : Quot.mk M0.vStep z1 = Quot.mk M0.vStep z2 := hM0v.2.2 z1 z2 u h1 h2
              refine ⟨M0, id, hM0v, hM0χ, hfD0, fun _ => rfl, fun _ _ h => h, fun _ _ h => h,
                ⟨SimpleGraph.Walk.copy .nil rfl hq, fun q hq' => ?_⟩, fun _ _ _ => Iff.rfl⟩
              rw [SimpleGraph.Walk.support_copy] at hq'
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq'
              exact ⟨z1, hq'.symm, u, by simp, h1⟩
            · obtain ⟨M1, emb, h1v, h1χ, hfD1, hlab1, hsv1, hadj1, hchord1, hsf1⟩ :=
                addChord_in_face hM0v hM0χ hfD0 hsf hnoD h1 h2 huv
              refine ⟨M1, emb, h1v, h1χ, hfD1, hlab1, hsv1, hadj1, ⟨.cons hchord1 .nil, fun q hq => ?_⟩, hsf1⟩
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · exact ⟨emb z1, rfl, u, by simp, (hlab1 z1).trans h1⟩
              · exact ⟨emb z2, rfl, v, by simp, (hlab1 z2).trans h2⟩
          -- Step 1: chord in `F₁` (`zb₁-zm₁`).
          obtain ⟨M1, e1, h1v, h1χ, hfD1, hlab1, hsv1, hadj1, ⟨w1, hw1⟩, hsf1_u⟩ :=
            hopt2 FS.hMann_v FS.hMann_χ FS.hf_D_ann_app hsf1 hnoD1 hlb1 hlm1
          have hnoD2_1 : ¬ M1.SameFace (e1 FS.f_D_ann) (e1 zb₂) := fun h =>
            hnoD2 ((hsf1_u zb₂ hsf12 FS.f_D_ann).mp h.symm).symm
          have hsf2_1 : M1.SameFace (e1 zb₂) (e1 zm₂) := (hsf1_u zb₂ hsf12 zm₂).mpr hsf2
          have hnot2C_1 : ¬ M1.SameFace (e1 zb₂) (e1 zc₁) := fun h =>
            hsf2C (((hsf1_u zb₂ hsf12 zc₁).mp h).trans hzc₁_sf.symm)
          have hsfC_1 : M1.SameFace (e1 zc₁) (e1 zc₂) :=
            (hsf1_u zc₁ (fun h => hsf1C (h.trans hzc₁_sf.symm)) zc₂).mpr (hzc₁_sf.symm.trans hzc₂_sf)
          have hnoDC_1 : ¬ M1.SameFace (e1 FS.f_D_ann) (e1 zc₁) := fun h =>
            FS.hf_ann_ne (((hsf1_u zc₁ (fun h' => hsf1C (h'.trans hzc₁_sf.symm)) FS.f_D_ann).mp h.symm).symm.trans hzc₁_sf.symm)
          -- Step 2: chord in `F₂` (`zb₂-zm₂`).
          obtain ⟨M2, e2, h2v, h2χ, hfD2, hlab2, hsv2, hadj2, ⟨w2, hw2⟩, hsf2_u⟩ :=
            hopt2 h1v h1χ hfD1 hsf2_1 hnoD2_1 ((hlab1 zb₂).trans hlb2) ((hlab1 zm₂).trans hlm2)
          have hsfC_2 : M2.SameFace (e2 (e1 zc₁)) (e2 (e1 zc₂)) :=
            (hsf2_u (e1 zc₁) hnot2C_1 (e1 zc₂)).mpr hsfC_1
          have hnoDC_2 : ¬ M2.SameFace (e2 (e1 FS.f_D_ann)) (e2 (e1 zc₁)) := fun h =>
            hnoDC_1 ((hsf2_u (e1 zc₁) hnot2C_1 (e1 FS.f_D_ann)).mp h.symm).symm
          -- Step 3: chord in `F_C` (`zc₁-zc₂`).
          obtain ⟨M3, e3, h3v, h3χ, hfD3, hlab3, hsv3, hadj3, ⟨wC, hwC⟩, _⟩ :=
            hopt2 h2v h2χ hfD2 hsfC_2 hnoDC_2
              ((hlab2 _).trans ((hlab1 zc₁).trans hzc₁_lab)) ((hlab2 _).trans ((hlab1 zc₂).trans hzc₂_lab))
          let emb := fun z => e3 (e2 (e1 z))
          have hlab123 : ∀ z, M3.lab (emb z) = FS.M_ann.lab z := fun z => (hlab3 _).trans ((hlab2 _).trans (hlab1 z))
          have hadj123 : ∀ a b, FS.M_ann.toMap.graph.Adj (Quot.mk FS.M_ann.vStep a) (Quot.mk FS.M_ann.vStep b) →
              M3.toMap.graph.Adj (Quot.mk M3.vStep (emb a)) (Quot.mk M3.vStep (emb b)) :=
            fun a b h => hadj3 _ _ (hadj2 _ _ (hadj1 a b h))
          obtain ⟨wq1, hwq1⟩ := lift_P_ann_walk_to_map FS h3v emb hlab123 hadj123 q₁
            ((hlab123 zm₁).trans hlm1) ((hlab123 zc₁).trans hzc₁_lab)
          obtain ⟨wq2, hwq2⟩ := lift_P_ann_walk_to_map FS h3v emb hlab123 hadj123 q₂
            ((hlab123 zm₂).trans hlm2) ((hlab123 zc₂).trans hzc₂_lab)
          -- Push `w1` from `M1` to `M3` and `w2` from `M2` to `M3` via quotient graph homs!
          let f23 : Quot M2.vStep → Quot M3.vStep :=
            Quot.lift (fun z => Quot.mk M3.vStep (e3 z)) (fun a b h => hsv3 a b (Quot.sound h))
          have hf23_adj : ∀ q1 q2, M2.toMap.graph.Adj q1 q2 → M3.toMap.graph.Adj (f23 q1) (f23 q2) := by
            intro q1 q2 hq; obtain ⟨a1, rfl⟩ := Quot.exists_rep q1; obtain ⟨a2, rfl⟩ := Quot.exists_rep q2
            exact hadj3 a1 a2 hq
          let f13 : Quot M1.vStep → Quot M3.vStep :=
            Quot.lift (fun z => Quot.mk M3.vStep (e3 (e2 z))) (fun a b h => hsv3 _ _ (hsv2 a b (Quot.sound h)))
          have hf13_adj : ∀ q1 q2, M1.toMap.graph.Adj q1 q2 → M3.toMap.graph.Adj (f13 q1) (f13 q2) := by
            intro q1 q2 hq; obtain ⟨a1, rfl⟩ := Quot.exists_rep q1; obtain ⟨a2, rfl⟩ := Quot.exists_rep q2
            exact hadj3 _ _ (hadj2 a1 a2 hq)
          let w1' := w1.map (⟨f13, fun {a b} h => hf13_adj a b h⟩ : M1.toMap.graph →g M3.toMap.graph)
          let w2' := w2.map (⟨f23, fun {a b} h => hf23_adj a b h⟩ : M2.toMap.graph →g M3.toMap.graph)
          let w_all := w1'.append (wq1.append (wC.append (wq2.reverse.append w2'.reverse)))
          refine hno_walk_of_conn M3 emb h3v h3χ hfD3 hlab123 hadj123 ⟨w_all, fun q hq => ?_⟩
          rcases (SimpleGraph.Walk.mem_support_append_iff w1' _).mp hq with h1 | hrest1
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at h1
            obtain ⟨q0, hq0, rfl⟩ := h1
            obtain ⟨z, hqz, x, hx, hzx⟩ := hw1 q0 hq0
            have hfz : f13 q0 = Quot.mk M3.vStep (e3 (e2 z)) := by rw [← hqz]
            refine ⟨e3 (e2 z), hfz.symm, x, ?_, (hlab3 _).trans ((hlab2 z).trans hzx)⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
            · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
                (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q₁))))
          · rcases (SimpleGraph.Walk.mem_support_append_iff wq1 _).mp hrest1 with h2 | hrest2
            · obtain ⟨z, hqz, x, hx, hzx⟩ := hwq1 q h2
              exact ⟨z, hqz, x, Finset.mem_coe.mpr
                (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))), hzx⟩
            · rcases (SimpleGraph.Walk.mem_support_append_iff wC _).mp hrest2 with h3 | hrest3
              · obtain ⟨z, hqz, x, hx, hzx⟩ := hwC q h3
                refine ⟨z, hqz, x, ?_, hzx⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₁))))
                · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q₂)))
              · rcases (SimpleGraph.Walk.mem_support_append_iff wq2.reverse _).mp hrest3 with h4 | h5
                · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h4
                  obtain ⟨z, hqz, x, hx, hzx⟩ := hwq2 q h4
                  exact ⟨z, hqz, x, Finset.mem_coe.mpr
                    (Finset.mem_union_right _ (List.mem_toFinset.mpr hx)), hzx⟩
                · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
                    SimpleGraph.Walk.support_map, List.mem_map] at h5
                  obtain ⟨q0, hq0, rfl⟩ := h5
                  obtain ⟨z, hqz, x, hx, hzx⟩ := hw2 q0 hq0
                  have hfz : f23 q0 = Quot.mk M3.vStep (e3 z) := by rw [← hqz]
                  refine ⟨e3 z, hfz.symm, x, ?_, (hlab3 z).trans hzx⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                  rcases hx with rfl | rfl
                  · exact Finset.mem_coe.mpr (by simp [S_ann, b₁, b₂])
                  · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                      (List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q₂)))
  exact ⟨b₁, b₂, m₁, m₂, c₁, c₂, q₁, q₂, hb₁A, hb₂B, hc₁, hc₂, hq₁, hq₂, hsep⟩

/-! ## Section 3: Vortex walk projection, private-hit terminal counting, and the depth bound -/

/-- Any `I.M_graph`-edge incident to a private vertex of a remaining piece `i` (`u ∈ remVerts I i \ I.ports i`)
has its other endpoint in `remVerts I i`. -/
private theorem remPiece_private_adj_only_piece (I : LiftInput) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i)
    {u v : ℕ} (hu_rem : u ∈ remVerts I i) (hu_np : u ∉ I.ports i)
    (huv : I.M_graph.adj.Adj u v) : v ∈ remVerts I i := by
  obtain ⟨xu, hxu, rfl⟩ := hu_rem
  have hu_notR : I.A_J.emb i xu ∉ I.R := by
    intro hR
    obtain ⟨p, hp, rfl⟩ := (I.A_J.emb_mem_R i xu hxu).mp hR
    exact hu_np (by rw [I.A_J.emb_port i p hp]; exact hp)
  have hu_ltJ : I.A_J.emb i xu < I.J.n := I.A_J.emb_lt i xu hxu
  rcases huv with ⟨_, e, he, hj⟩
  change e ∈ (assemble I.C_M_graph I.portsExt I.PGext).edges at he
  rcases List.mem_append.mp he with he_ctx | he_ext
  · simp only [LiftInput.C_M_graph, LiftInput.mKeepEdges, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and] at he_ctx
    obtain ⟨eJ, _, rfl⟩ := he_ctx
    rcases I.A_J.edge_cover eJ with ⟨b, hb⟩ | ⟨i', f', hf'⟩
    · have hb_in := I.A_J.base_edges_in_R (I.base.edge b) (List.getElem_mem b.2)
      rw [← hb, I.A_J.baseEdge_eq b] at hj
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hu_notR (h1 ▸ hb_in.1)).elim
      · exact (hu_notR (h2 ▸ hb_in.2)).elim
    · rw [← hf', I.A_J.pieceEdge_eq i' f'] at hj
      have hvalid := (I.P_J i').valid _ (List.getElem_mem f'.2)
      by_cases hii' : i' = i
      · subst hii'
        rcases hj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨_, hvalid.2, h2⟩
        · exact ⟨_, hvalid.1, h1⟩
      · exfalso; apply hu_notR
        rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact I.A_J.private_disjoint i i' (Ne.symm hii') xu hxu _ hvalid.1 h1.symm
        · exact I.A_J.private_disjoint i i' (Ne.symm hii') xu hxu _ hvalid.2 h2.symm
  · -- Edge of an assembled exterior `P_G` piece: both endpoints are either in `portsExt ⊆ R` or `≥ C_M_graph.n ≥ J.n`!
    let hA_M := assemble_assembly I.C_M_graph_isValid I.portsExt I.PGext I.portsExt_subset_M
    have hnot_ext : ∀ j : Fin I.kExt, ∀ x < (I.PGext j).graph.n,
        assembleEmb I.C_M_graph I.portsExt I.PGext j x ≠ I.A_J.emb i xu := by
      intro j x hx hEq
      have hlt_ctx : I.A_J.emb i xu < I.C_M_graph.n := by
        dsimp only [LiftInput.C_M_graph]; omega
      have hmem_ctx : hA_M.emb j x ∈ (Context.ofGraph I.C_M_graph I.C_M_graph_isValid).verts := by
        change assembleEmb I.C_M_graph I.portsExt I.PGext j x ∈ (Context.ofGraph I.C_M_graph I.C_M_graph_isValid).verts
        rw [hEq]; exact Finset.mem_range.mpr hlt_ctx
      obtain ⟨p, hp, rfl⟩ := (hA_M.emb_mem_ctx j x hx).mp hmem_ctx
      have hport_eq : assembleEmb I.C_M_graph I.portsExt I.PGext j ((I.PGext j).portVert p) = p :=
        hA_M.emb_port j p hp
      rw [hport_eq] at hEq
      exact hu_notR (hEq ▸ I.A_J.ports_subset I.extList[j] hp)
    -- Unfold `assemble` piece edges:
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he_ext
    obtain ⟨j, eP, heP, rfl⟩ := he_ext
    have hvP := (I.PGext j).valid eP heP
    rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hnot_ext j eP.1 hvP.1 h1).elim
    · exact (hnot_ext j eP.2 hvP.2 h2).elim

/-- Any `Nodup` walk `p` in `I.M_graph.adj` between `a, b ∈ FS.D` that visits a private vertex
of a remaining piece `i` (`z ∈ remVerts I i \ I.ports i`) must contain at least TWO distinct
terminals of `I.ports i`. -/
private theorem path_hitting_rem_priv_uses_two_ports (I : LiftInput) (M : MixedCylinder I)
    (FS : AnnulusSplit I M) {i : Fin I.k} (hrem : ¬ I.IsExteriorPiece i)
    {a b : ℕ} (haD : a ∈ FS.D) (hbD : b ∈ FS.D)
    (p : I.M_graph.adj.Walk a b) (hnd : p.support.Nodup)
    {z : ℕ} (hz : z ∈ p.support) (hz_rem : z ∈ remVerts I i) (hz_np : z ∉ I.ports i) :
    ∃ p₁ p₂ : ℕ, p₁ ∈ I.ports i ∧ p₂ ∈ I.ports i ∧ p₁ ≠ p₂ ∧ p₁ ∈ p.support ∧ p₂ ∈ p.support := by
  have hexit : ∀ {u v : ℕ} (w : I.M_graph.adj.Walk u v),
      u ∈ remVerts I i → u ∉ I.ports i → (v ∈ remVerts I i → v ∈ I.ports i) →
      ∃ q ∈ w.support, q ∈ I.ports i := by
    intro u v w
    induction w with
    | nil => intro hr hnp hv; exact (hnp (hv hr)).elim
    | @cons x y _ hxy rest ih =>
      intro hx_rem hx_np hv_end
      have hy_rem : y ∈ remVerts I i := remPiece_private_adj_only_piece I hrem hx_rem hx_np hxy
      by_cases hyp : y ∈ I.ports i
      · exact ⟨y, List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support rest), hyp⟩
      · obtain ⟨q, hq, hqp⟩ := ih hy_rem hyp hv_end
        exact ⟨q, List.mem_cons_of_mem x hq, hqp⟩
  let pL := p.takeUntil z hz
  let pR := p.dropUntil z hz
  have hsplit : pL.append pR = p := p.take_spec hz
  obtain ⟨p₁, hp₁_mem, hp₁_port⟩ := hexit pL.reverse hz_rem hz_np (FS.hD_no_rem_priv a haD i hrem)
  obtain ⟨p₂, hp₂_mem, hp₂_port⟩ := hexit pR hz_rem hz_np (FS.hD_no_rem_priv b hbD i hrem)
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp₁_mem
  have hp₁_ne_z : p₁ ≠ z := fun h => hz_np (h ▸ hp₁_port)
  have hp₂_ne_z : p₂ ≠ z := fun h => hz_np (h ▸ hp₂_port)
  have hp₁_sub : p₁ ∈ p.support := SimpleGraph.Walk.support_takeUntil_subset_support p hz hp₁_mem
  have hp₂_sub : p₂ ∈ p.support := SimpleGraph.Walk.support_dropUntil_subset_support p hz hp₂_mem
  have hp_ne : p₁ ≠ p₂ := by
    intro hEq; subst hEq
    -- `p.support = pL.support.dropLast ++ pR.support` with `z` as head of `pR.support` and last of `pL.support`!
    have hsupp_eq : p.support = pL.support.dropLast ++ pR.support := by
      rw [← hsplit, SimpleGraph.Walk.support_append]
      -- `support_append` gives `pL.support ++ pR.support.tail`, which equals `pL.support.dropLast ++ pR.support`!
      have hneL : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
      have hlastL : pL.support.getLast hneL = z := SimpleGraph.Walk.getLast_support pL
      have hR_eq : pR.support = z :: pR.support.tail := by
        cases pR <;> rfl
      conv_lhs => rw [← List.dropLast_append_getLast hneL, hlastL]
      rw [List.append_assoc, List.singleton_append, ← hR_eq]
    rw [hsupp_eq] at hnd
    have hp₁_in_drop : p₁ ∈ pL.support.dropLast := by
      have hneL : pL.support ≠ [] := SimpleGraph.Walk.support_ne_nil pL
      have hlastL : pL.support.getLast hneL = z := SimpleGraph.Walk.getLast_support pL
      have hdrop := List.dropLast_append_getLast hneL
      rw [hlastL] at hdrop
      have h1 : p₁ ∈ pL.support.dropLast ++ [z] := hdrop.symm ▸ hp₁_mem
      rcases List.mem_append.mp h1 with h | h
      · exact h
      · simp at h; exact (hp₁_ne_z h).elim
    exact (List.nodup_append.mp hnd).2.2 p₁ hp₁_in_drop p₁ hp₂_mem rfl
  exact ⟨p₁, p₂, hp₁_port, hp₂_port, hp_ne, hp₁_sub, hp₂_sub⟩

/-- Project any walk in `(c_new.toSociety I.M_graph).graph.adj` between vertices of `FS.D` onto
a walk in `(FS.P_ann.union H_M).adj` whose support is a subset of the original walk's support. -/
private theorem project_vortex_walk (I : LiftInput) (M : MixedCylinder I) (FS : AnnulusSplit I M) :
    let c_new := FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1
    let c_HM := M.R_M.cells[M.R_M.center]'M.hRM_cyl.1
    let S_new := c_new.toSociety I.M_graph
    let H_M := (c_HM.toSociety I.M_graph).graph
    ∀ {a b : ℕ}, a ∈ FS.D → b ∈ FS.D →
      ∀ w : S_new.graph.adj.Walk a b,
      ∃ w' : (FS.P_ann.union H_M).adj.Walk a b, ∀ x ∈ w'.support, x ∈ w.support := by
  intro c_new c_HM S_new H_M a b haD hbD w
  -- Every vertex in `M.V_ext ∪ I.cH.verts` is "visible" to `FS.P_ann ∪ H_M`.
  let Vis : ℕ → Prop := fun v => v ∈ M.V_ext ∨ v ∈ I.cH.verts
  have hstep_class : ∀ {u v : ℕ}, S_new.graph.adj.Adj u v →
      H_M.adj.Adj u v ∨
      ∃ idx : Fin M.R_M.cells.length, idx.1 ≠ M.R_M.center ∧
        u ∈ M.R_M.cells[idx].verts ∧ v ∈ M.R_M.cells[idx].verts ∧
        (∀ x ∈ M.R_M.cells[idx].ports, ∀ y ∈ M.R_M.cells[idx].ports, x ≠ y → FS.P_ann.adj.Adj x y) := by
    intro u v ⟨hne, e, he, hj⟩
    simp only [S_new, Cell.toSociety, List.mem_map] at he
    obtain ⟨j, hj_e, rfl⟩ := he
    obtain ⟨hjm, _, _⟩ := FS.hR_new_rend.2.2.2.2.2.2.2.1 c_new (List.getElem_mem FS.hR_new_cyl.1) j hj_e
    have hedge_eq : I.M_graph.edges.getD j (0, 0) = I.M_graph.edge ⟨j, hjm⟩ := List.getD_eq_getElem _ _ hjm
    rcases FS.hR_new_vortex_edges j hj_e with hj_cE | ⟨idx, hidx_ne, hj_idx, _, hclq⟩
    · left
      refine ⟨hne, I.M_graph.edges.getD j (0, 0), ?_, hj⟩
      simp only [H_M, c_HM, Cell.toSociety, List.mem_map]
      exact ⟨j, M.hRM_vortex.2.2.symm ▸ hj_cE, rfl⟩
    · right
      obtain ⟨_, hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) j hj_idx
      rw [hedge_eq] at hj
      refine ⟨idx, hidx_ne, ?_, ?_, hclq⟩
      · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv1; exact hv2
      · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv2; exact hv1
  -- Strong induction on `w.length` for any `u, v` with `Vis u` and `Vis v`!
  have hmain : ∀ (n : ℕ) (u : ℕ), Vis u → ∀ (p : S_new.graph.adj.Walk u b), p.length ≤ n →
      ∃ w' : (FS.P_ann.union H_M).adj.Walk u b, ∀ x ∈ w'.support, x ∈ p.support := by
    intro n
    induction n with
    | zero =>
      intro u _ p hlen
      cases p with
      | nil => exact ⟨.nil, fun x hx => hx⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u huV p hlen
      cases p with
      | nil => exact ⟨.nil, fun x hx => hx⟩
      | @cons _ v _ huv rest =>
        rcases hstep_class huv with hHM | ⟨idx, hidx_ne, hu_c, hv_c, hclq⟩
        · have hvV : Vis v := by
            rcases hHM with ⟨_, e, he, hj⟩
            simp only [H_M, c_HM, Cell.toSociety, List.mem_map] at he
            obtain ⟨j, hj_e, rfl⟩ := he
            obtain ⟨hjm, hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 c_HM (List.getElem_mem M.hRM_cyl.1) j hj_e
            rw [List.getD_eq_getElem _ _ hjm] at hj
            rw [M.hRM_vortex.2.1] at hv1 hv2
            exact Or.inr (by rcases hj with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv2; exact hv1)
          obtain ⟨w', hw'⟩ := ih v hvV rest (by simp at hlen; omega)
          refine ⟨.cons ((Graph.union_adj_iff FS.P_ann H_M u v).mpr (Or.inr hHM)) w', fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem u (hw' x hx')
        · -- Edge `(u, v)` lies in absorbed non-vortex cell `idx`. Since `Vis u` and
          -- `u ∈ cells[idx].verts`,
          -- `u` MUST be in `M.V_ext` and hence in `cells[idx].ports`!
          have hu_Vext : u ∈ M.V_ext := by
            rcases huV with h | hcH
            · exact h
            · exact (M.hRM_nodes u).mp
                (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx ⟨M.R_M.center, M.hRM_cyl.1⟩
                  (fun h => hidx_ne (congrArg Fin.val h)) u hu_c (by simpa [M.hRM_vortex.2.1] using hcH))
          have hu_port : u ∈ M.R_M.cells[idx].ports :=
            M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) u hu_c ((M.hRM_nodes u).mpr hu_Vext)
          -- Find the FIRST vertex `v'` of `rest` in `M.V_ext`: it must lie in `cells[idx].ports`!
          have hfirst : ∀ (a0 b0 : ℕ) (r : S_new.graph.adj.Walk a0 b0),
              b0 ∈ FS.D → a0 ∈ M.R_M.cells[idx].verts →
              ∃ (v' : ℕ) (r2 : S_new.graph.adj.Walk v' b0),
                v' ∈ M.R_M.cells[idx].ports ∧ v' ∈ M.V_ext ∧ r2.length ≤ r.length ∧
                (∀ x ∈ r2.support, x ∈ r.support) := by
            intro a0 b0 r
            induction r with
            | nil =>
              intro hb0D hb_c
              have hb_V : _ ∈ M.V_ext := FS.hD_sub _ hb0D
              exact ⟨_, .nil,
                M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) _ hb_c ((M.hRM_nodes _).mpr hb_V),
                hb_V, le_rfl, fun x hx => hx⟩
            | @cons x y _ hxy tl ihr =>
              intro hb0D hx_c
              by_cases hxV : x ∈ M.V_ext
              · exact ⟨x, .cons hxy tl,
                  M.hRM_rend.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) x hx_c ((M.hRM_nodes x).mpr hxV),
                  hxV, le_rfl, fun z hz => hz⟩
              · -- `x ∈ cells[idx].verts \ M.V_ext`, so edge `(x, y)` MUST also be in `cells[idx]`!
                have hy_c : y ∈ M.R_M.cells[idx].verts := by
                  rcases hstep_class hxy with hHM' | ⟨idx', _, hx_c', hy_c', _⟩
                  · rcases hHM' with ⟨_, e', he', hj'⟩
                    simp only [H_M, c_HM, Cell.toSociety, List.mem_map] at he'
                    obtain ⟨j', hj'_e, rfl⟩ := he'
                    obtain ⟨hjm', hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 c_HM (List.getElem_mem M.hRM_cyl.1) j' hj'_e
                    rw [List.getD_eq_getElem _ _ hjm'] at hj'
                    have hx_cH : x ∈ c_HM.verts := by rcases hj' with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hv1; exact hv2
                    exact (hxV ((M.hRM_nodes x).mp
                      (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx ⟨M.R_M.center, M.hRM_cyl.1⟩
                        (fun h => hidx_ne (congrArg Fin.val h)) x hx_c hx_cH))).elim
                  · have hidx_eq : idx' = idx := by
                      by_contra hne
                      exact hxV ((M.hRM_nodes x).mp
                        (M.hRM_rend.2.2.2.2.2.2.2.2.2.2.2 idx' idx hne x hx_c' hx_c))
                    exact hidx_eq ▸ hy_c'
                obtain ⟨v', r2, hv'_p, hv'_V, hr2len, hr2s⟩ := ihr hb0D hy_c
                exact ⟨v', r2, hv'_p, hv'_V, by simp; omega, fun z hz => List.mem_cons_of_mem x (hr2s z hz)⟩
          obtain ⟨v', r2, hv'_port, hv'_V, hr2len, hr2s⟩ := hfirst v b rest hbD hv_c
          obtain ⟨w2, hw2⟩ := ih v' (Or.inl hv'_V) r2 (by simp at hlen; omega)
          by_cases huv' : u = v'
          · subst huv'
            exact ⟨w2, fun x hx => List.mem_cons_of_mem u (hr2s x (hw2 x hx))⟩
          · have hPuv' : FS.P_ann.adj.Adj u v' := hclq u hu_port v' hv'_port huv'
            refine ⟨.cons ((Graph.union_adj_iff FS.P_ann H_M u v').mpr (Or.inl hPuv')) w2, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem u (hr2s x (hw2 x hx'))
  exact hmain w.length a (Or.inl (FS.hD_sub a haD)) w le_rfl

public section

/-- **Step 8 of Lemma 8.7:** The society of the new vortex `c_new` on `D`
in `I.M_graph` has depth at most `I.d + 2 * (I.s / 2) + 6`. -/
theorem annulus_vortex_society_depth_le (I : LiftInput) (M : MixedCylinder I) (FS : AnnulusSplit I M) :
    ((FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1).toSociety I.M_graph).depth ≤
      I.d + 2 * (I.s / 2) + 6 := by
  classical
  let c_new := FS.R_new.cells[FS.R_new.center]'FS.hR_new_cyl.1
  let c_HM := M.R_M.cells[M.R_M.center]'M.hRM_cyl.1
  let S_new := c_new.toSociety I.M_graph
  let S_HM := c_HM.toSociety I.M_graph
  let H_M := S_HM.graph
  have hSnew_valid : S_new.IsValid := Cell.toSociety_isValid FS.hR_new_rend (List.getElem_mem FS.hR_new_cyl.1)
  have hSHM_valid : S_HM.IsValid := Cell.toSociety_isValid M.hRM_rend (List.getElem_mem M.hRM_cyl.1)
  have hSHM_sites : S_HM.sites = I.C := M.hRM_vortex.1
  have hSHM_depth : (Society.mk H_M I.C).depth ≤ I.d := by
    have h1 := (Rendition.depthAtMost_iff_cellSociety_depth_le M.hRM_rend I.d).mp M.hRM_depth c_HM
      (List.getElem_mem M.hRM_cyl.1) (by rw [M.hRM_vortex.1]; exact I.four_le_Ω_and_C.2)
    have hEq : S_HM = Society.mk H_M I.C := by
      show Society.mk S_HM.graph S_HM.sites = Society.mk H_M I.C
      rw [hSHM_sites]
    exact hEq ▸ h1
  -- Build `PlaneAnnulus FS.P_ann H_M FS.D I.C`!
  have hAnn : PlaneAnnulus FS.P_ann H_M FS.D I.C := {
    P_valid := FS.hP_ann_valid
    H_valid := hSHM_valid.1
    O_nodup := FS.hD_nodup
    O_lt := fun v hv => FS.hP_ann_n ▸ M.hRM_rend.2.2.1 v ((M.hRM_nodes v).mpr (FS.hD_sub v hv))
    I_nodup := I.C_nodup
    I_lt := fun v hv => hSHM_valid.2.2 v (hSHM_sites.symm ▸ hv)
    map := FS.M_ann
    map_valid := FS.hMann_v
    map_sphere := FS.hMann_χ
    outer := FS.f_D_ann
    inner := FS.f_C_ann
    faces_ne := FS.hf_ann_ne
    outer_order := FS.hf_D_ann_app
    inner_order := FS.hf_C_ann_app
    P_drawn := FS.hP_ann_drawn
    meet_only_I := fun v ⟨u, hvu⟩ hvP => by
      have hv_cH : v ∈ I.cH.verts := by
        rcases hvu with ⟨_, e, he, hj⟩
        simp only [H_M, S_HM, c_HM, Cell.toSociety, List.mem_map] at he
        obtain ⟨j, hj_e, rfl⟩ := he
        obtain ⟨hjm, hv1, hv2⟩ := M.hRM_rend.2.2.2.2.2.2.2.1 c_HM (List.getElem_mem M.hRM_cyl.1) j hj_e
        rw [List.getD_eq_getElem _ _ hjm] at hj
        rw [M.hRM_vortex.2.1] at hv1 hv2
        rcases hj with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hv1; exact hv2
      have hv_Vext : v ∈ M.V_ext := by
        rcases hvP with hvD | ⟨w, hvw⟩
        · exact FS.hD_sub v hvD
        · exact FS.hV_in_sub (FS.hP_ann_verts v w hvw).1
      exact M.hRM_cH_cap v hv_cH (Finset.mem_sdiff.mp hv_Vext).1
  }
  -- Apply `lemma_8_5` on `S_new`: bound `S_new.graph.minCut A B` for every
  -- `IsIntervalPartition FS.D A B`!
  rw [lemma_8_5 hSnew_valid]
  have hSnew_sites : S_new.sites = FS.D := FS.hR_new_vortex_ports
  unfold Society.maxIntervalCut
  apply csSup_le'
  rintro m ⟨A, B, hpart, rfl⟩
  rw [hSnew_sites] at hpart
  have hA_sub : A ⊆ Finset.range S_new.graph.n := fun v hv =>
    Finset.mem_range.mpr (hSnew_valid.2.2 v (hSnew_sites.symm ▸
      List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B hv)))
  have hB_sub : B ⊆ Finset.range S_new.graph.n := fun v hv =>
    Finset.mem_range.mpr (hSnew_valid.2.2 v (hSnew_sites.symm ▸
      List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hv)))
  obtain ⟨P, hP_disj⟩ := (Graph.hasDisjointPaths_iff_le_minCut hSnew_valid.1 hA_sub hB_sub).mpr le_rfl
  -- Now `P : Fin (S_new.graph.minCut A B) → Graph.ABPath S_new.graph A B`!
  -- Apply `annulus_break_cut` and `lemma_8_6_cut`!
  obtain ⟨b₁, b₂, m₁, m₂, c₁, c₂, q₁, q₂, _, _, _, _, hq₁, hq₂, hS_ann_sep⟩ :=
    annulus_break_cut I M FS hpart
  let S_ann : Finset ℕ := ({b₁, b₂} : Finset ℕ) ∪ q₁.support.toFinset ∪ q₂.support.toFinset
  obtain ⟨T_H, _, hTH_card, hST_sep⟩ := lemma_8_6_cut hAnn hpart hS_ann_sep
  -- Every path `P t` (which is a `SimpleGraph.Walk` in `S_new.graph.adj` from `a ∈ A ⊆ D` to `b ∈ B ⊆ D`)
  -- MUST hit `S_ann ∪ T_H`!
  have hP_hits : ∀ t : Fin (S_new.graph.minCut A B),
      ∃ x ∈ (P t).walk.support, x ∈ S_ann ∪ T_H := by
    intro t
    by_contra hno
    push Not at hno
    have haA : (P t).start ∈ A := (P t).start_mem
    have hbB : (P t).finish ∈ B := (P t).finish_mem
    have haD : (P t).start ∈ FS.D := List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B haA)
    have hbD : (P t).finish ∈ FS.D := List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A hbB)
    obtain ⟨w', hw'⟩ := project_vortex_walk I M FS haD hbD (P t).walk
    have ha_not : (P t).start ∉ S_ann ∪ T_H := hno _ (SimpleGraph.Walk.start_mem_support _)
    have hb_not : (P t).finish ∉ S_ann ∪ T_H := hno _ (SimpleGraph.Walk.end_mem_support _)
    have ha_lt : (P t).start < (FS.P_ann.union H_M).n := by
      have := hAnn.O_lt _ haD; exact lt_of_lt_of_le this (le_max_left _ _)
    have hb_lt : (P t).finish < (FS.P_ann.union H_M).n := by
      have := hAnn.O_lt _ hbD; exact lt_of_lt_of_le this (le_max_left _ _)
    have hvalid_U : (FS.P_ann.union H_M).IsValid := by
      intro e he; rcases List.mem_append.mp he with h | h
      · exact ⟨lt_of_lt_of_le (FS.hP_ann_valid e h).1 (le_max_left _ _),
          lt_of_lt_of_le (FS.hP_ann_valid e h).2 (le_max_left _ _)⟩
      · exact ⟨lt_of_lt_of_le (hSHM_valid.1 e h).1 (le_max_right _ _),
          lt_of_lt_of_le (hSHM_valid.1 e h).2 (le_max_right _ _)⟩
    have hw'_ind : ∀ {u v : ℕ} (ww : (FS.P_ann.union H_M).adj.Walk u v)
        (hu : u < (FS.P_ann.union H_M).n ∧ u ∉ S_ann ∪ T_H)
        (hv : v < (FS.P_ann.union H_M).n ∧ v ∉ S_ann ∪ T_H),
        (∀ x ∈ ww.support, x ∉ S_ann ∪ T_H) →
        ((FS.P_ann.union H_M).adj.induce {x | x < (FS.P_ann.union H_M).n ∧ x ∉ S_ann ∪ T_H}).Reachable
          ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v ww
      induction ww with
      | nil => intro hu hv _; exact .refl _
      | @cons x y _ hxy tl ih =>
        intro hx hv hoff
        have hy_lt : y < (FS.P_ann.union H_M).n := (hvalid_U.adj_lt hxy).2
        have hy_not : y ∉ S_ann ∪ T_H := hoff y (List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support tl))
        exact (SimpleGraph.Adj.reachable
            (show ((FS.P_ann.union H_M).adj.induce
              {x | x < (FS.P_ann.union H_M).n ∧ x ∉ S_ann ∪ T_H}).Adj ⟨x, hx⟩ ⟨y, hy_lt, hy_not⟩ from hxy)).trans
          (ih ⟨hy_lt, hy_not⟩ hv (fun z hz => hoff z (List.mem_cons_of_mem x hz)))
    exact hST_sep.2 (P t).start (Finset.mem_sdiff.mpr ⟨haA, ha_not⟩) ha_lt
      (P t).finish (Finset.mem_sdiff.mpr ⟨hbB, hb_not⟩) hb_lt
      (hw'_ind w' ⟨ha_lt, ha_not⟩ ⟨hb_lt, hb_not⟩ (fun x hx => hno x (hw' x hx)))
  -- Helper: lift any walk in `S_new.graph.adj` to `I.M_graph.adj` with the same support.
  have hSnew_to_M : ∀ {u v : ℕ} (ww : S_new.graph.adj.Walk u v),
      ∃ ww' : I.M_graph.adj.Walk u v, ww'.support = ww.support := by
    intro u v ww
    induction ww with
    | nil => exact ⟨.nil, rfl⟩
    | @cons x y _ hxy tl ih =>
      have hMxy : I.M_graph.adj.Adj x y := by
        rcases hxy with ⟨hne, e, he, hj⟩
        simp only [S_new, Cell.toSociety, List.mem_map] at he
        obtain ⟨j, hj_e, rfl⟩ := he
        obtain ⟨hjm, _, _⟩ := FS.hR_new_rend.2.2.2.2.2.2.2.1 c_new (List.getElem_mem FS.hR_new_cyl.1) j hj_e
        rw [List.getD_eq_getElem _ _ hjm] at hj
        exact ⟨hne, I.M_graph.edge ⟨j, hjm⟩, List.getElem_mem hjm, hj⟩
      obtain ⟨tl', htl'⟩ := ih
      exact ⟨.cons hMxy tl', by simp [htl']⟩
  -- Counting helper 1: number of paths hitting any finite set `U` is `≤ U.card`!
  have hcard_hit : ∀ U : Finset ℕ,
      (Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
        ∃ x ∈ (P t).walk.support, x ∈ U).card ≤ U.card := by
    intro U
    let F := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
      ∃ x ∈ (P t).walk.support, x ∈ U
    have hch : ∀ t ∈ F, ∃ x ∈ U, x ∈ (P t).walk.support := fun t ht => by
      obtain ⟨x, hx1, hx2⟩ := (Finset.mem_filter.mp ht).2; exact ⟨x, hx2, hx1⟩
    let f : {t // t ∈ F} → ℕ := fun t => (hch t.1 t.2).choose
    have hf_in : ∀ t : {t // t ∈ F}, f t ∈ U := fun t => (hch t.1 t.2).choose_spec.1
    have hf_inj : Function.Injective (fun t : {t // t ∈ F} => (⟨f t, hf_in t⟩ : U)) := by
      rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hEq
      have hval : f ⟨t₁, ht₁⟩ = f ⟨t₂, ht₂⟩ := congrArg Subtype.val hEq
      apply Subtype.ext
      by_contra hne
      exact hP_disj t₁ t₂ hne (f ⟨t₁, ht₁⟩) (hch t₁ ht₁).choose_spec.2 (hval ▸ (hch t₂ ht₂).choose_spec.2)
    have hc := Fintype.card_le_of_injective _ hf_inj
    simpa [Fintype.card_coe] using hc
  -- Counting helper 2: number of paths hitting `q.support.toFinset \ {m}` is `≤ I.s / 2 + 1`!
  have hcard_route : ∀ {m c0 : ℕ} (q : FS.P_ann.adj.Walk m c0),
      ((m ∈ I.C ∧ q.support = [m]) ∨
        ∃ (i : Fin I.k) (_ : ¬ I.IsExteriorPiece i) (Q : Finset ℕ),
          Q ⊆ I.ports i ∧ Q.card ≤ 2 ∧
          ∀ z ∈ q.support, z ≠ m → z ∈ remVerts I i ∧ (z ∈ I.ports i → z ∈ Q)) →
      (Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
        ∃ x ∈ (P t).walk.support, x ∈ q.support ∧ x ≠ m).card ≤ I.s / 2 + 1 := by
    intro m c0 q hq_prop
    let F_all := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
      ∃ x ∈ (P t).walk.support, x ∈ q.support ∧ x ≠ m
    change F_all.card ≤ I.s / 2 + 1
    rcases hq_prop with ⟨_, hq_nil⟩ | ⟨i, hrem, Q, hQsub, hQcard, hq_in⟩
    · have hF0 : F_all = ∅ := by
        ext t; simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨x, _, hx, hne⟩; rw [hq_nil, List.mem_singleton] at hx; exact hne hx
      rw [hF0]; simp
    · let F_priv := F_all.filter fun t =>
        ∃ x ∈ (P t).walk.support, x ∈ remVerts I i ∧ x ∉ I.ports i
      let F_port := F_all.filter fun t =>
        ¬ ∃ x ∈ (P t).walk.support, x ∈ remVerts I i ∧ x ∉ I.ports i
      have hun : F_priv ∪ F_port = F_all := by
        ext t; simp only [F_priv, F_port, Finset.mem_union, Finset.mem_filter]
        by_cases h : ∃ x ∈ (P t).walk.support, x ∈ remVerts I i ∧ x ∉ I.ports i <;> simp [h]
      have hdj : Disjoint F_priv F_port := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hF_split : F_all.card = F_priv.card + F_port.card := by
        rw [← hun, Finset.card_union_of_disjoint hdj]
      -- Bound `F_port.card ≤ Q.card ≤ 2`: every `t ∈ F_port` hits `Q`!
      have hFport_le2 : F_port.card ≤ 2 := by
        have hsub : F_port ⊆ Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
            ∃ x ∈ (P t).walk.support, x ∈ Q := by
          intro t ht
          obtain ⟨htA, hnot_priv⟩ := Finset.mem_filter.mp ht
          obtain ⟨x, hxP, hxq, hxm⟩ := (Finset.mem_filter.mp htA).2
          obtain ⟨hx_rem, hx_Q⟩ := hq_in x hxq hxm
          have hxp : x ∈ I.ports i := by
            by_contra hnp; exact hnot_priv ⟨x, hxP, hx_rem, hnp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, hx_Q hxp⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans (hcard_hit Q) hQcard)
      -- Bound `2 * F_priv.card + F_port.card ≤ (I.ports i).card ≤ I.s`:
      -- Every `t ∈ F_priv` has `≥ 2` distinct vertices in `(P t).walk.support ∩ I.ports i`,
      -- and every `t ∈ F_port` has `≥ 1` vertex in `(P t).walk.support ∩ I.ports i`!
      let hitPorts : Fin (S_new.graph.minCut A B) → Finset ℕ := fun t =>
        (I.ports i).filter fun p => p ∈ (P t).walk.support
      have hhit_disj : Set.PairwiseDisjoint (F_all : Set (Fin (S_new.graph.minCut A B))) hitPorts := by
        intro t₁ _ t₂ _ hne
        show Disjoint (hitPorts t₁) (hitPorts t₂)
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hP_disj t₁ t₂ hne v (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
      have hhit_sub : F_all.biUnion hitPorts ⊆ I.ports i := by
        intro v hv
        obtain ⟨t, _, hvt⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_filter.mp hvt).1
      have hsum_le : ∑ t ∈ F_all, (hitPorts t).card ≤ I.s := by
        rw [← Finset.card_biUnion hhit_disj]
        exact le_trans (Finset.card_le_card hhit_sub) (I.hports_s i)
      have hpriv_ge2 : ∀ t ∈ F_priv, 2 ≤ (hitPorts t).card := by
        intro t ht
        obtain ⟨_, z, hzP, hz_rem, hz_np⟩ := Finset.mem_filter.mp ht
        have haD : (P t).start ∈ FS.D :=
          List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_left B (P t).start_mem)
        have hbD : (P t).finish ∈ FS.D :=
          List.mem_toFinset.mp (hpart.2.2.2.2.2 ▸ Finset.mem_union_right A (P t).finish_mem)
        obtain ⟨wM, hwM⟩ := hSnew_to_M (P t).walk
        obtain ⟨p₁, p₂, hp₁, hp₂, hp_ne, hp₁s, hp₂s⟩ :=
          path_hitting_rem_priv_uses_two_ports I M FS hrem haD hbD wM
            (hwM ▸ (P t).isPath.support_nodup) (hwM ▸ hzP) hz_rem hz_np
        have hsub2 : ({p₁, p₂} : Finset ℕ) ⊆ hitPorts t := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hp₁, hwM ▸ hp₁s⟩
          · exact Finset.mem_filter.mpr ⟨hp₂, hwM ▸ hp₂s⟩
        have hcard2 : ({p₁, p₂} : Finset ℕ).card = 2 := Finset.card_pair hp_ne
        exact hcard2 ▸ Finset.card_le_card hsub2
      have hport_ge1 : ∀ t ∈ F_port, 1 ≤ (hitPorts t).card := by
        intro t ht
        obtain ⟨htA, hnot_priv⟩ := Finset.mem_filter.mp ht
        obtain ⟨x, hxP, hxq, hxm⟩ := (Finset.mem_filter.mp htA).2
        obtain ⟨hx_rem, _⟩ := hq_in x hxq hxm
        have hxp : x ∈ I.ports i := by
          by_contra hnp; exact hnot_priv ⟨x, hxP, hx_rem, hnp⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxp, hxP⟩⟩
      have hsum_split : ∑ t ∈ F_all, (hitPorts t).card =
          ∑ t ∈ F_priv, (hitPorts t).card + ∑ t ∈ F_port, (hitPorts t).card := by
        rw [← hun, Finset.sum_union hdj]
      have h1 : 2 * F_priv.card ≤ ∑ t ∈ F_priv, (hitPorts t).card := by
        calc 2 * F_priv.card = ∑ _t ∈ F_priv, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ t ∈ F_priv, (hitPorts t).card := Finset.sum_le_sum hpriv_ge2
      have h2 : F_port.card ≤ ∑ t ∈ F_port, (hitPorts t).card := by
        calc F_port.card = ∑ _t ∈ F_port, 1 := by simp
          _ ≤ ∑ t ∈ F_port, (hitPorts t).card := Finset.sum_le_sum hport_ge1
      omega
  -- Cover `Finset.univ` by the 5 hit sets: `T_H`, `{b₁, b₂, m₁, m₂}`, `q₁ \ {m₁}`, `q₂ \ {m₂}`!
  let U_TH := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
    ∃ x ∈ (P t).walk.support, x ∈ T_H
  let U_pts := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
    ∃ x ∈ (P t).walk.support, x ∈ ({b₁, b₂, m₁, m₂} : Finset ℕ)
  let U_q1 := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
    ∃ x ∈ (P t).walk.support, x ∈ q₁.support ∧ x ≠ m₁
  let U_q2 := Finset.univ.filter fun t : Fin (S_new.graph.minCut A B) =>
    ∃ x ∈ (P t).walk.support, x ∈ q₂.support ∧ x ≠ m₂
  have hcov : (Finset.univ : Finset (Fin (S_new.graph.minCut A B))) ⊆ U_TH ∪ U_pts ∪ U_q1 ∪ U_q2 := by
    intro t _
    obtain ⟨x, hxP, hxS⟩ := hP_hits t
    simp only [Finset.mem_union] at hxS ⊢
    rcases hxS with hxAnn | hxT
    · simp only [S_ann, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hxAnn
      rcases hxAnn with ((rfl | rfl) | hx1) | hx2
      · left; left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, by simp⟩
      · left; left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, by simp⟩
      · by_cases h : x = m₁
        · left; left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, by simp [h]⟩
        · left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, hx1, h⟩
      · by_cases h : x = m₂
        · left; left; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, by simp [h]⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, hx2, h⟩
    · left; left; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxP, hxT⟩
  have hcard_univ : S_new.graph.minCut A B ≤ U_TH.card + U_pts.card + U_q1.card + U_q2.card := by
    have h1 := Finset.card_le_card hcov
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le (U_TH ∪ U_pts ∪ U_q1) U_q2
    have h3 := Finset.card_union_le (U_TH ∪ U_pts) U_q1
    have h4 := Finset.card_union_le U_TH U_pts
    omega
  have hU_TH : U_TH.card ≤ I.d := le_trans (hcard_hit T_H) (le_trans hTH_card hSHM_depth)
  have hU_pts : U_pts.card ≤ 4 := le_trans (hcard_hit _) (by
    have h1 := Finset.card_insert_le b₁ ({b₂, m₁, m₂} : Finset ℕ)
    have h2 := Finset.card_insert_le b₂ ({m₁, m₂} : Finset ℕ)
    have h3 := Finset.card_le_two (a := m₁) (b := m₂)
    omega)
  have hU_q1 : U_q1.card ≤ I.s / 2 + 1 := hcard_route q₁ hq₁
  have hU_q2 : U_q2.card ≤ I.s / 2 + 1 := hcard_route q₂ hq₂
  omega

end

end MinorDecomp
