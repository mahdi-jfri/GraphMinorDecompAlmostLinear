module

public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.RowsOrCliqueApex
public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Lean.Existence
public import MinorDecomp.Bridge.Lean
import MinorDecomp.Lean.Bodlaender
import Mathlib.Data.Fintype.Powerset
import MinorDecomp.Wram.FastArithHook

/-!
# Transfer lemmas for the rows-or-clique step of Lemma 14.1

This file proves folio and terminal-partition transfer lemmas for **the rows-or-clique step of Lemma
14.1** ("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

- `hasMinor_completeGraph_of_folio_eq`: when `h ≤ d'`, equal detail-`d'` folios transfer
  `K_h`-minors (modeling the `K_h`-minor as a row on `S` of detail `≤ h ≤ d'`).
- `hasDisjointPaths_of_terminalFolio_eq`: equal terminal folios on `Z₁ ∪ Z₂` transfer
  `k` pairwise vertex-disjoint `(Z₁, Z₂)`-paths.
- `GraphIso`: vertex-bijection isomorphism preserving `adj`, `folioVia`, `HasDisjointPaths`,
  and `HasMinor`.
-/

namespace MinorDecomp

public section

/-! ## Section 1: Transfer lemmas for `K_h`-minors, disjoint paths, and graph isomorphisms -/

/-- When `h ≤ d'`, equality of detail-`d'` folios on `S` preserves `K_h`-minors
(the rows-or-clique step of Lemma 14.1: any `K_h`-minor in `G₁` defines a row on `S` of detail at
most `h ≤ d'`). -/
theorem hasMinor_completeGraph_of_folio_eq {G₁ G₂ : Graph} {S : Finset ℕ} {h d' : ℕ}
    (hd : h ≤ d') (hfol : folio G₁ S d' = folio G₂ S d')
    (hmin : (completeGraph h).HasMinor G₁) :
    (completeGraph h).HasMinor G₂ := by
  classical
  obtain ⟨M, hM⟩ := hmin
  let br (u : Fin h) : Finset ℕ := (M.branch.getD u.1 []).toFinset
  have hbr_mem : ∀ (u : Fin h) (v : ℕ), v ∈ br u ↔ v ∈ M.branchSet u.1 := fun _ _ => List.mem_toFinset
  have hbr_coe : ∀ u : Fin h, (br u : Set ℕ) = M.branchSet u.1 := fun u => by ext v; exact hbr_mem u v
  let R : Row S :=
    { n := h
      graph := ⊤
      label := fun u => br u ∩ S
      label_subset := fun _ => Finset.inter_subset_right
      label_disjoint := fun u v huv => by
        rw [Finset.disjoint_left]; intro x hxu hxv
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv))
          ((hbr_mem u x).mp (Finset.mem_inter.mp hxu).1)
          ((hbr_mem v x).mp (Finset.mem_inter.mp hxv).1) }
  have hR_det : R.detail ≤ d' := by
    refine le_trans ?_ hd
    calc R.detail = (Finset.univ.filter fun v : Fin h => R.label v = ∅).card := rfl
      _ ≤ (Finset.univ : Finset (Fin h)).card := Finset.card_filter_le _ _
      _ = h := by simp
  have hR_G1 : R.HasModel G₁ := by
    refine ⟨RowModel.mkOfAdj br
      (fun u v hv => hM.2.2.1 u.1 u.2 v ((hbr_mem u v).mp hv))
      (fun u => by rw [hbr_coe u]; exact hM.2.2.2.1 u.1 u.2)
      (fun u v huv => by
        rw [Finset.disjoint_left]; intro x hxu hxv
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 u.1 u.2 v.1 v.2 (Fin.val_ne_of_ne huv))
          ((hbr_mem u x).mp hxu) ((hbr_mem v x).mp hxv))
      (fun _ => rfl)
      (fun u v huv => ?_)⟩
    have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    have hu2 : u.1 < h := u.2
    have hv2 : v.1 < h := v.2
    have hminmax : min u.1 v.1 < max u.1 v.1 ∧ max u.1 v.1 < h := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; wr_omega
      · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; wr_omega
    have he : (min u.1 v.1, max u.1 v.1) ∈ (completeGraph h).edges :=
      mem_completeGraph_edges_iff.mpr hminmax
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp he
    obtain ⟨hm, a, ha, b, hb, hjoin⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    change a ∈ M.branchSet ((completeGraph h).edges[j]'hj).1 at ha
    change b ∈ M.branchSet ((completeGraph h).edges[j]'hj).2 at hb
    rw [hEq] at ha hb
    have hab : a ≠ b := fun h =>
      Set.disjoint_left.mp (hM.2.2.2.2.1 _ (lt_trans hminmax.1 hminmax.2) _ hminmax.2 (ne_of_lt hminmax.1)) ha (h ▸ hb)
    have hadj : G₁.adj.Adj a b := ⟨hab, G₁.edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hjoin⟩
    rcases le_or_gt u.1 v.1 with hle | hgt
    · rw [Nat.min_eq_left hle] at ha; rw [Nat.max_eq_right hle] at hb
      exact ⟨a, (hbr_mem u a).mpr ha, b, (hbr_mem v b).mpr hb, hadj⟩
    · rw [Nat.min_eq_right (le_of_lt hgt)] at ha; rw [Nat.max_eq_left (le_of_lt hgt)] at hb
      exact ⟨b, (hbr_mem u b).mpr hb, a, (hbr_mem v a).mpr ha, hadj.symm⟩
  obtain ⟨N⟩ := ((folio_eq_iff.mp hfol) R hR_det).mp hR_G1
  -- Build a `MinorModel` of `completeGraph h` in `G₂` from `N`!
  have hex_e : ∀ j : Fin (completeGraph h).m, ∃ idx : Fin G₂.m,
      ∃ a ∈ N.branch ⟨((completeGraph h).edge j).1, (completeGraph_isValid h _ (List.getElem_mem j.2)).1⟩,
      ∃ b ∈ N.branch ⟨((completeGraph h).edge j).2, (completeGraph_isValid h _ (List.getElem_mem j.2)).2⟩,
        Joins (G₂.edge idx) a b := by
    intro j
    have hlt := completeGraph_isValid h _ (List.getElem_mem j.2)
    have hne : (⟨((completeGraph h).edge j).1, hlt.1⟩ : Fin h) ≠ ⟨((completeGraph h).edge j).2, hlt.2⟩ :=
      fun hEq => (completeGraph_isSimple h).2.1 _ (List.getElem_mem j.2) (congrArg Fin.val hEq)
    exact N.has_join _ _ hne
  choose fIdx fa hfa fb hfb hfj using hex_e
  let M₂ : MinorModel :=
    { branch := (List.finRange h).map fun u => (N.branch u).toList
      edge := (List.finRange (completeGraph h).m).map fun j => (fIdx j).1 }
  have hM₂_bset : ∀ (x : ℕ) (hx : x < h), M₂.branchSet x = (N.branch ⟨x, hx⟩ : Set ℕ) := by
    intro x hx
    ext v; change v ∈ M₂.branch.getD x [] ↔ v ∈ N.branch ⟨x, hx⟩
    rw [List.getD_eq_getElem _ _ (by simp [M₂, hx]), List.getElem_map, List.getElem_finRange]
    simp
  refine ⟨M₂, by simp [M₂, completeGraph], by simp [M₂], ?_, ?_, ?_, ?_⟩
  · intro x hx v hv; rw [hM₂_bset x hx] at hv; exact N.branch_subset ⟨x, hx⟩ v hv
  · intro x hx; rw [hM₂_bset x hx]; exact N.branch_connected ⟨x, hx⟩
  · intro x hx y hy hxy
    rw [hM₂_bset x hx, hM₂_bset y hy, Finset.disjoint_coe]
    exact N.branch_disjoint ⟨x, hx⟩ ⟨y, hy⟩ (fun hEq => hxy (congrArg Fin.val hEq))
  · intro j
    have hlt : ((completeGraph h).edge j).1 < h ∧ ((completeGraph h).edge j).2 < h :=
      completeGraph_isValid h ((completeGraph h).edge j) (List.getElem_mem j.2)
    have hget : M₂.edge.getD j.1 0 = (fIdx j).1 := by
      dsimp only [M₂]
      rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]; rfl
    refine ⟨hget.symm ▸ (fIdx j).2, fa j, by rw [hM₂_bset _ hlt.1]; exact hfa j,
      fb j, by rw [hM₂_bset _ hlt.2]; exact hfb j, ?_⟩
    have hfin : (⟨M₂.edge.getD j.1 0, hget.symm ▸ (fIdx j).2⟩ : Fin G₂.m) = fIdx j := Fin.ext hget
    rw [hfin]; exact hfj j

/-- Every walk's vertex support induces a connected subgraph of `G`. -/
private lemma walk_support_isConnectedSet {G : Graph} {a b : ℕ} (w : G.adj.Walk a b) :
    G.IsConnectedSet (w.support.toFinset : Set ℕ) := by
  classical
  refine { nonempty := ⟨⟨a, List.mem_toFinset.mpr w.start_mem_support⟩⟩, preconnected := ?_ }
  have hto_b : ∀ v (hv : v ∈ w.support.toFinset),
      (G.adj.induce (w.support.toFinset : Set ℕ)).Reachable ⟨v, hv⟩
        ⟨b, List.mem_toFinset.mpr w.end_mem_support⟩ := by
    induction w with
    | @nil x =>
      intro v hv
      have hEq : v = x := by simpa using hv
      subst hEq; exact .refl _
    | @cons x y z hxy rest ih =>
      intro v hv
      have hv' : v = x ∨ v ∈ rest.support := by simpa using hv
      have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy rest).support.toFinset :=
        List.mem_toFinset.mpr (List.mem_cons_of_mem _ rest.start_mem_support)
      have hsub_reach : ∀ u (hu : u ∈ rest.support.toFinset),
          (G.adj.induce ((SimpleGraph.Walk.cons hxy rest).support.toFinset : Set ℕ)).Reachable
            ⟨u, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hu))⟩
            ⟨z, List.mem_toFinset.mpr (List.mem_cons_of_mem _ rest.end_mem_support)⟩ := by
        intro u hu
        obtain ⟨q⟩ := ih u hu
        let emb : (G.adj.induce (rest.support.toFinset : Set ℕ)) →g
            (G.adj.induce ((SimpleGraph.Walk.cons hxy rest).support.toFinset : Set ℕ)) :=
          ⟨fun s => ⟨s.1, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp s.2))⟩,
           fun h => h⟩
        exact ⟨q.map emb⟩
      rcases hv' with rfl | hvr
      · have hstep : (G.adj.induce ((SimpleGraph.Walk.cons hxy rest).support.toFinset : Set ℕ)).Adj
            ⟨v, hv⟩ ⟨y, hy_mem⟩ := hxy
        exact (SimpleGraph.Adj.reachable hstep).trans
          (hsub_reach y (List.mem_toFinset.mpr rest.start_mem_support))
      · exact hsub_reach v (List.mem_toFinset.mpr hvr)
  exact fun x y => (hto_b x.1 x.2).trans (hto_b y.1 y.2).symm

/-- Equal terminal folios on `Z₁ ∪ Z₂` preserve `k` pairwise vertex-disjoint `(Z₁, Z₂)`-paths
(the rows-or-clique step of Lemma 14.1: substituting child pieces with the same terminal partitions
preserves `m`-linkedness on the bag). -/
theorem hasDisjointPaths_of_terminalFolio_eq {G₁ G₂ : Graph} {Z₁ Z₂ : Finset ℕ} {k : ℕ}
    (hG₁ : G₁.IsValid) (hZ₁ : Z₁ ⊆ Finset.range G₁.n)
    (hterm : terminalFolio G₁ (Z₁ ∪ Z₂) = terminalFolio G₂ (Z₁ ∪ Z₂))
    (hdp : G₁.HasDisjointPaths Z₁ Z₂ k) :
    G₂.HasDisjointPaths Z₁ Z₂ k := by
  classical
  obtain ⟨P, hPdisj⟩ := hdp
  let br (i : Fin k) : Finset ℕ := (P i).walk.support.toFinset
  have hbr_sub : ∀ i v, v ∈ br i → v < G₁.n := by
    intro i v hv
    have hvs : v ∈ (P i).walk.support := List.mem_toFinset.mp hv
    have hadj_lt : ∀ {x y : ℕ}, G₁.adj.Adj x y → x < G₁.n ∧ y < G₁.n := by
      intro x y ⟨_, e, he, hj⟩
      have hlt := hG₁ e he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hlt; exact ⟨hlt.2, hlt.1⟩]
    suffices ∀ {x y : ℕ} (q : G₁.adj.Walk x y), x < G₁.n → ∀ w ∈ q.support, w < G₁.n from
      this (P i).walk (Finset.mem_range.mp (hZ₁ (P i).start_mem)) v hvs
    intro x y q
    induction q with
    | nil => intro hx w hw'; exact (List.mem_singleton.mp hw') ▸ hx
    | @cons x₁ x₂ _ h12 _ ih =>
      intro hx w hw'
      rcases List.mem_cons.mp hw' with rfl | hwr
      · exact hx
      · exact ih (hadj_lt h12).2 w hwr
  let R : Row (Z₁ ∪ Z₂) :=
    { n := k
      graph := ⊥
      label := fun i => br i ∩ (Z₁ ∪ Z₂)
      label_subset := fun _ => Finset.inter_subset_right
      label_disjoint := fun i j hij => by
        rw [Finset.disjoint_left]; intro v hvi hvj
        exact hPdisj i j hij v
          (List.mem_toFinset.mp (Finset.mem_inter.mp hvi).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp hvj).1) }
  have hR_tp : R.IsTerminalPartition := by
    refine ⟨rfl, ?_⟩
    unfold Row.detail
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hne
    have hstart : (P i).start ∈ R.label i := Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (P i).walk.start_mem_support, Finset.mem_union_left _ (P i).start_mem⟩
    rw [hne] at hstart; exact Finset.notMem_empty _ hstart
  have hR_G1 : R.HasModel G₁ :=
    ⟨RowModel.mkOfAdj br hbr_sub (fun i => walk_support_isConnectedSet (P i).walk)
      (fun i j hij => by
        rw [Finset.disjoint_left]; intro v hvi hvj
        exact hPdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj))
      (fun _ => rfl) (fun _ _ h => False.elim h)⟩
  obtain ⟨N⟩ := ((terminalFolio_eq_iff.mp hterm) R hR_tp).mp hR_G1
  -- Extract a simple path in `G₂[N.branch i]` from `(P i).start ∈ Z₁` to `(P i).finish ∈ Z₂`!
  have hex_path : ∀ i : Fin k, ∃ q : G₂.XYPath Z₁ Z₂, ∀ v ∈ q.walk.support, v ∈ N.branch i := by
    intro i
    have hs : (P i).start ∈ N.branch i := by
      have hm : (P i).start ∈ R.label i := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (P i).walk.start_mem_support, Finset.mem_union_left _ (P i).start_mem⟩
      rw [← N.branch_inter_names i] at hm; exact (Finset.mem_inter.mp hm).1
    have hf : (P i).finish ∈ N.branch i := by
      have hm : (P i).finish ∈ R.label i := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (P i).walk.end_mem_support, Finset.mem_union_right _ (P i).finish_mem⟩
      rw [← N.branch_inter_names i] at hm; exact (Finset.mem_inter.mp hm).1
    obtain ⟨w⟩ := (N.branch_connected i).preconnected ⟨(P i).start, hs⟩ ⟨(P i).finish, hf⟩
    let wG := w.map (SimpleGraph.Embedding.induce (N.branch i : Set ℕ)).toHom
    refine ⟨⟨(P i).start, (P i).finish, (P i).start_mem, (P i).finish_mem, wG.toPath.1, wG.toPath.2⟩,
      fun v hv => ?_⟩
    have hv' := wG.support_toPath_subset_support hv
    dsimp only [wG] at hv'
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv'
    obtain ⟨⟨z, hz⟩, _, rfl⟩ := hv'; exact hz
  choose Q hQsub using hex_path
  exact ⟨Q, fun i j hij v hvi hvj =>
    Finset.disjoint_left.mp (N.branch_disjoint i j hij) (hQsub i v hvi) (hQsub j v hvj)⟩

/-- Vertex-bijection isomorphism between two valid `Graph`s. -/
structure GraphIso (G₁ G₂ : Graph) where
  toFun : ℕ → ℕ
  invFun : ℕ → ℕ
  to_lt : ∀ v < G₁.n, toFun v < G₂.n
  inv_lt : ∀ v < G₂.n, invFun v < G₁.n
  left_inv : ∀ v < G₁.n, invFun (toFun v) = v
  right_inv : ∀ v < G₂.n, toFun (invFun v) = v
  map_adj : ∀ u < G₁.n, ∀ v < G₁.n, G₂.adj.Adj (toFun u) (toFun v) ↔ G₁.adj.Adj u v

namespace GraphIso

def symm {G₁ G₂ : Graph} (e : GraphIso G₁ G₂) : GraphIso G₂ G₁ where
  toFun := e.invFun
  invFun := e.toFun
  to_lt := e.inv_lt
  inv_lt := e.to_lt
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_adj u hu v hv := by
    have h := e.map_adj (e.invFun u) (e.inv_lt u hu) (e.invFun v) (e.inv_lt v hv)
    rw [e.right_inv u hu, e.right_inv v hv] at h
    exact h.symm

theorem injOn {G₁ G₂ : Graph} (e : GraphIso G₁ G₂) {S : Finset ℕ} (hS : S ⊆ Finset.range G₁.n) :
    Set.InjOn e.toFun S := by
  intro u hu v hv hEq
  rw [← e.left_inv u (Finset.mem_range.mp (hS hu)), ← e.left_inv v (Finset.mem_range.mp (hS hv)), hEq]

theorem folioVia_eq {G₁ G₂ : Graph} (e : GraphIso G₁ G₂)
    {S : Finset ℕ} (hS : S ⊆ Finset.range G₁.n) (d : ℕ) :
    folioVia G₂ S e.toFun (e.injOn hS) d = folio G₁ S d := by
  classical
  rw [← folioVia_id G₁ S d, folioVia_eq_iff]
  intro R _
  have hid_iff : (R.map id (Set.injOn_id _)).HasModel G₁ ↔ R.HasModel G₁ := by
    constructor <;> rintro ⟨M⟩ <;>
      exact ⟨⟨M.branch, M.branch_subset, M.branch_connected, M.branch_disjoint,
        fun u => by
          have := M.branch_inter_names u
          simpa [Row.map, Finset.image_id] using this, M.has_join⟩⟩
  rw [hid_iff]
  have hpush : ∀ {A B : Graph} (f : GraphIso A B) {T : Finset ℕ} (hT : T ⊆ Finset.range A.n)
      (R₀ : Row T), R₀.HasModel A → (R₀.map f.toFun (f.injOn hT)).HasModel B := by
    intro A B f T hT R₀ ⟨M⟩
    refine ⟨RowModel.mkOfAdj
      (fun u => (M.branch u).image f.toFun)
      (fun u v hv => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact f.to_lt a (M.branch_subset u a ha))
      (fun u => by
        obtain ⟨a₀, ha₀⟩ := M.branch_nonempty u
        refine { nonempty := ⟨⟨f.toFun a₀, Finset.mem_image_of_mem _ ha₀⟩⟩, preconnected := ?_ }
        rintro ⟨_, ha⟩ ⟨_, hb⟩
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨w⟩ := (M.branch_connected u).preconnected ⟨a, ha'⟩ ⟨b, hb'⟩
        let emb : (A.adj.induce (M.branch u : Set ℕ)) →g (B.adj.induce ((M.branch u).image f.toFun : Set ℕ)) :=
          ⟨fun z => ⟨f.toFun z.1, Finset.mem_image_of_mem _ z.2⟩,
           fun {s t} hst => (f.map_adj s.1 (M.branch_subset u s.1 s.2) t.1 (M.branch_subset u t.1 t.2)).mpr hst⟩
        exact ⟨w.map emb⟩)
      (fun u v huv => by
        rw [Finset.disjoint_left]; intro z hzu hzv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzu
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hzv
        have hab : b = a := by
          rw [← f.left_inv b (M.branch_subset v b hb), ← f.left_inv a (M.branch_subset u a ha), hba]
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha (hab ▸ hb))
      (fun u => by
        ext z; simp only [Row.map, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨t, ht, hta⟩⟩
          have hat : t = a := by
            rw [← f.left_inv t (Finset.mem_range.mp (hT ht)), ← f.left_inv a (M.branch_subset u a ha), hta]
          subst hat
          have hmem : t ∈ M.branch u ∩ T := Finset.mem_inter.mpr ⟨ha, ht⟩
          rw [M.branch_inter_names u] at hmem
          exact ⟨t, hmem, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          have hmem : t ∈ M.branch u ∩ T := by rw [M.branch_inter_names u]; exact ht
          exact ⟨⟨t, (Finset.mem_inter.mp hmem).1, rfl⟩, ⟨t, (Finset.mem_inter.mp hmem).2, rfl⟩⟩)
      (fun u v huv => by
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        exact ⟨f.toFun a, Finset.mem_image_of_mem _ ha, f.toFun b, Finset.mem_image_of_mem _ hb,
          (f.map_adj a (M.branch_subset u a ha) b (M.branch_subset v b hb)).mpr hab⟩)⟩
  constructor
  · intro hM₂
    have hS₂ : S.image e.toFun ⊆ Finset.range G₂.n := fun z hz => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_range.mpr (e.to_lt a (Finset.mem_range.mp (hS ha)))
    have hback := hpush e.symm hS₂ (R.map e.toFun (e.injOn hS)) hM₂
    -- Direct cast via `himg`:
    have himg : (S.image e.toFun).image e.symm.toFun = S := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa [symm, e.left_inv a (Finset.mem_range.mp (hS ha))] using ha
      · intro hx; exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv x (Finset.mem_range.mp (hS hx))⟩
    obtain ⟨M₁⟩ := hback
    refine ⟨⟨M₁.branch, M₁.branch_subset, M₁.branch_connected, M₁.branch_disjoint, ?_, M₁.has_join⟩⟩
    intro u
    calc M₁.branch u ∩ S
        = M₁.branch u ∩ (S.image e.toFun).image e.symm.toFun := congrArg (M₁.branch u ∩ ·) himg.symm
      _ = ((R.map e.toFun (e.injOn hS)).map e.symm.toFun (e.symm.injOn hS₂)).label u :=
            M₁.branch_inter_names u
      _ = R.label u := by
            ext x; simp only [Row.map, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              simpa [symm, e.left_inv a (Finset.mem_range.mp (hS (R.label_subset u ha)))] using ha
            · intro hx
              exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv x (Finset.mem_range.mp (hS (R.label_subset u hx)))⟩
  · exact hpush e hS R

end GraphIso

end

end MinorDecomp
