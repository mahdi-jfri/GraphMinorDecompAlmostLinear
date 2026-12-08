module

public import MinorDecomp.Grid.ApexGridTree
public import MinorDecomp.Wram.Module
public import WordRAM.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 emission and linked Word-RAM program for `[KPS, Lemma 5.7]`

This file completes the deterministic linear-time `O_{h, p}(G.size + 1)` Word-RAM algorithm for
`[KPS, Lemma 5.7]` (`arXiv:2404.03958v1`, pp. 39–41; used in the rows-or-clique step of Lemma 14.1
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026)):

1. **Pure helpers**: `RootedTree.pathUp` step / `Nodup` / connectivity lemmas, `agStarOf` mapping
   selected star-tree paths into the hypotheses of `explicitTopApexModel_spec`, and total cell/vertex
   budget bounds.
2. **Phase 2 emission procedures (`agEmitMod`)**:
   - `agAppendCell`: appends `M.branch[agOrientCell q tr r c]` to `outAddr` via `copySlice`.
   - `agEmitHorizSeg` / `agEmitVertSeg`: appends a horizontal or vertical coordinate segment.
   - `agEmitStem` / `agEmitUTurn`: appends the vertical stem and concentric 3-segment U-turn.
   - `agAppendStarPath`: walks `par` upward from `attV` to `child`, emitting `T₀.pathUp child attV`.
   - `agEmitOneBranch`: straight-line composition emitting `encList` of branch `(i, j)`.
   - `agEmitEdges`: emits `encList` of the joining edges of `explicitTopApexModel`.
   - `agEmitTopApex`: emits the complete `1 :: u :: M'.encode` output into `outAddr`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers for prefix writing, `pathUp`, and `agStarOf` -/

private lemma ag_range_split {n t : ℕ} (ht : t ≤ n) :
    List.range n = List.range t ++ (List.range n).drop t := by
  have htake : (List.range n).take t = List.range t := by
    refine List.ext_getElem (by simp; wr_omega) fun i hi1 hi2 => by
      rw [List.getElem_take, List.getElem_range, List.getElem_range]
  rw [← htake, List.take_append_drop]

lemma ag_range_sublist {n t : ℕ} (ht : t ≤ n) :
    (List.range t).Sublist (List.range n) := by
  rw [ag_range_split ht]; exact List.sublist_append_left _ _

lemma ag_targets_getElem_add {K : ℕ} (f : ℕ → List ℕ) {c t : ℕ}
    (hc : c < K) (ht : t < (f c).length) :
    (targets K f)[start f c + t]'(by
      rw [length_targets]; have hle := start_mono f (show c + 1 ≤ K by wr_omega)
      rw [start_succ] at hle; wr_omega) = (f c)[t]'ht := by
  rw [← List.getD_eq_getElem _ 0, targets_getD hc ht, List.getD_eq_getElem _ _ ht]

lemma ag_list_set_at_prefix_end {base pref : List ℕ} {val : ℕ}
    (hfit : pref.length < base.length) :
    (pref ++ base.drop pref.length).set pref.length val =
      (pref ++ [val]) ++ base.drop (pref.length + 1) := by
  have hdrop : base.drop pref.length = base[pref.length]'hfit :: base.drop (pref.length + 1) :=
    List.drop_eq_getElem_cons hfit
  rw [hdrop, List.set_append]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
    List.singleton_append]

private lemma ag_list_copySlice_prefix_end {src base pref : List ℕ} {lo m : ℕ} :
    (pref ++ base.drop pref.length).take pref.length ++
      (((src.drop lo).take m) ++
        (pref ++ base.drop pref.length).drop (pref.length + m)) =
      (pref ++ (src.drop lo).take m) ++ base.drop (pref.length + m) := by
  rw [List.take_append_of_le_length (le_refl _), List.take_length,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm, List.append_assoc]

private lemma ag_targets_slice_eq {K : ℕ} {f : ℕ → List ℕ} {c : ℕ} (hc : c < K) :
    ((targets K f).drop (start f c)).take (f c).length = f c := by
  have hblen := length_targets K f
  have hsm := start_mono f (show c + 1 ≤ K by wr_omega)
  have hss := start_succ f c
  exact List.ext_getElem (by rw [List.length_take, List.length_drop, hblen]; wr_omega) fun j hj1 hj2 => by
    rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
      targets_getD hc hj2, List.getD_eq_getElem _ _ hj2]

private lemma ag_pathUpFuel_eq_of_depth_le (T : RootedTree) :
    ∀ n m u v, v ∈ T.nodes → T.depth v ≤ n → T.depth v ≤ m → T.isAnc u v →
      T.pathUpFuel n u v = T.pathUpFuel m u v := by
  intro n
  induction n with
  | zero =>
    intro m u v hv hdn hdm hanc
    have hd0 : T.depth v = 0 := by wr_omega
    unfold RootedTree.isAnc at hanc; rw [hd0] at hanc
    change u = v at hanc; subst hanc
    cases m <;> simp [RootedTree.pathUpFuel]
  | succ n ih =>
    intro m u v hv hdn hdm hanc
    cases m with
    | zero =>
      have hd0 : T.depth v = 0 := by wr_omega
      unfold RootedTree.isAnc at hanc; rw [hd0] at hanc
      change u = v at hanc; subst hanc
      simp [RootedTree.pathUpFuel]
    | succ m =>
      unfold RootedTree.pathUpFuel
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte]
      · simp only [huv, ↓reduceIte]
        rcases (T.isAnc_iff_eq_or_par hv).mp hanc with rfl | ⟨hv_ne, hanc_p⟩
        · exact (huv rfl).elim
        · have hp_mem := T.par_mem v hv hv_ne
          have hdp := T.depth_par v hv hv_ne
          rw [ih m u (T.par v) hp_mem (by wr_omega) (by wr_omega) hanc_p]

lemma pathUp_eq_singleton (T : RootedTree) (u : ℕ) :
    T.pathUp u u = [u] := by
  unfold RootedTree.pathUp
  cases T.depth u <;> simp [RootedTree.pathUpFuel]

lemma pathUp_eq_cons (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.isAnc u v)
    (hne : v ≠ u) :
    v ≠ T.root ∧ T.par v ∈ T.nodes ∧ T.isAnc u (T.par v) ∧
      T.pathUp u v = v :: T.pathUp u (T.par v) := by
  rcases (T.isAnc_iff_eq_or_par hv).mp hanc with rfl | ⟨hv_ne, hanc_p⟩
  · exact (hne rfl).elim
  · have hp_mem := T.par_mem v hv hv_ne
    have hdp := T.depth_par v hv hv_ne
    refine ⟨hv_ne, hp_mem, hanc_p, ?_⟩
    unfold RootedTree.pathUp
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by wr_omega : T.depth v ≠ 0)
    rw [hk, RootedTree.pathUpFuel]
    have hne' : u ≠ v := Ne.symm hne
    simp only [hne', ↓reduceIte]
    congr 1
    exact ag_pathUpFuel_eq_of_depth_le T k (T.depth (T.par v)) u (T.par v) hp_mem (by wr_omega) (le_refl _) hanc_p

lemma pathUp_nodup (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.isAnc u v) :
    (T.pathUp u v).Nodup := by
  generalize hd : T.depth v = d
  induction d using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases hvu : v = u
    · subst hvu; rw [pathUp_eq_singleton]; exact List.nodup_singleton _
    · obtain ⟨hv_ne, hp_mem, hanc_p, hcons⟩ := pathUp_eq_cons T hv hanc hvu
      have hdp := T.depth_par v hv hv_ne
      rw [hcons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (T.depth (T.par v)) (by wr_omega) hp_mem hanc_p rfl⟩
      have hprops := T.pathUpFuel_props (T.depth (T.par v)) u (T.par v) hp_mem (le_refl _) hanc_p
      have hanc_vp : T.isAnc v (T.par v) := (hprops.2.2.2.1 v hmem).2
      have hle := T.isAnc_depth_le hp_mem hanc_vp
      wr_omega

lemma pathUp_props_full (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.isAnc u v) :
    let P := T.pathUp u v
    P ≠ [] ∧ P.Nodup ∧ P.head? = some v ∧ P.getLast? = some u ∧
    (∀ w ∈ P, w ∈ T.subtree u ∧ T.isAnc w v) ∧
    (∀ (i : ℕ) (hi : i + 1 < P.length), P[i] ∈ T.nodes ∧ P[i] ≠ T.root ∧ T.par P[i] = P[i + 1]) := by
  have hp := T.pathUpFuel_props (T.depth v) u v hv (le_refl _) hanc
  exact ⟨hp.1, pathUp_nodup T hv hanc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-- Star path attached to branch `x : Fin (p * p)` of `grid p p`, matching `agAppendStarPath`. -/
def agStarOf (T₀ : RootedTree) (n p : ℕ) (attArr sLeaf sChild selIdx : List ℕ)
    (x : Fin (p * p)) : List ℕ :=
  let sl := agSlot p (x.1 / p) (x.1 % p)
  let sidx := selIdx.getD sl 0
  let ch := sChild.getD sidx 0
  let attV := attArr.getD (sLeaf.getD sidx 0) 0
  if ch = n then [] else T₀.pathUp ch attV

/-- Soundness of `agStarOf` + `explicitGridModel`: satisfies every hypothesis of
`explicitTopApexModel_spec`, producing `IsTopApexGrid G p u M'` with `M'.branch.flatten.length ≤ G.n`. -/
theorem ag_explicitTopApex_from_phase1 {h p : ℕ} {G : Graph} {M : MinorModel} {T₀ : RootedTree}
    {u tr : ℕ} {inApex attArr rArr cArr sLeaf sChild selIdx selRows : List ℕ}
    (_hh2 : 2 ≤ h) (hp1 : 1 ≤ p)
    (hG : G.IsValid)
    (hM : M.IsModel (apexGrid (apexGridOrder h p)) G)
    (hM_nd : ∀ y < apexGridOrder h p * apexGridOrder h p + 1, (M.branch.getD y []).Nodup)
    (hinLen : inApex.length = G.n)
    (hinIff : ∀ v < G.n, inApex.getD v 0 = 1 ↔ v ∈ M.branch.getD (apexGridOrder h p * apexGridOrder h p) [])
    (hT₀_nodes : T₀.nodes = (M.branch.getD (apexGridOrder h p * apexGridOrder h p) []).toFinset)
    (hT₀_adj : ∀ v ∈ T₀.nodes, v ≠ T₀.root → G.adj.Adj v (T₀.par v))
    (hu_mem : u ∈ T₀.nodes)
    (hattProps : ∀ idx < agNumY h p, attArr.getD idx 0 = agAttachVert h p G M inApex idx ∧
      rArr.getD idx 0 = (agCoordY h p idx).1 ∧ cArr.getD idx 0 = (agCoordY h p idx).2)
    (hstarVal : ValidStarList T₀ G.n (agNumY h p) (p ^ 4) u attArr sLeaf sChild (p ^ 4))
    (hvalidR : ValidMarkedRows (apexGridOrder h p) p (agMargin h p) (apexGridOrder h p - 1 - agMargin h p) selRows)
    (hselOk : ∀ t < p * p, selIdx.getD t 0 < p ^ 4 ∧
      ((tr = 0 ∧ rArr.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0) ∨
       (tr = 1 ∧ cArr.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0)))
    (hselInj : ∀ t₁ < p * p, ∀ t₂ < p * p, t₁ ≠ t₂ → selIdx.getD t₁ 0 ≠ selIdx.getD t₂ 0) :
    let q := apexGridOrder h p
    let mgn := agMargin h p
    let Mgrid := explicitGridModel q p mgn (q - 1 - mgn) tr selRows
    let star := agStarOf T₀ G.n p attArr sLeaf sChild selIdx
    let M' := explicitTopApexModel p M Mgrid star
    IsTopApexGrid G p u M' ∧
    (∀ x < p * p, (M'.branch.getD x []).Nodup) ∧
    M'.branch.flatten.length ≤ G.n ∧
    Mgrid.branch.flatten.length ≤ q * q := by
  wr_set q := apexGridOrder h p
  wr_set mgn := agMargin h p
  wr_set numY := agNumY h p
  wr_set Mgrid := explicitGridModel q p mgn (q - 1 - mgn) tr selRows
  have hu_br : u ∈ M.branchSet (q * q) := by
    have := hT₀_nodes ▸ hu_mem; exact List.mem_toFinset.mp this
  obtain ⟨hMgrid, hMgrid_get, hMgrid_nd⟩ := explicitGridModel_isModel (tr := tr) hvalidR
  have hleaf_lt : ∀ x : Fin (p * p),
      sLeaf.getD (selIdx.getD (agSlot p (x.1 / p) (x.1 % p)) 0) 0 < numY := by
    intro x
    have hsl := agSlot_lt (Nat.div_lt_of_lt_mul x.2) (Nat.mod_lt x.1 (by wr_omega))
    exact (hstarVal.2.2.2.1 _ (hselOk _ hsl).1).1
  let cell : Fin (p * p) → Fin (q * q) := fun x =>
    ⟨agCellY h p (sLeaf.getD (selIdx.getD (agSlot p (x.1 / p) (x.1 % p)) 0) 0), agCellY_lt (hleaf_lt x)⟩
  have hcell_in : ∀ x : Fin (p * p), (cell x).1 ∈ Mgrid.branchSet x.1 := by
    intro x
    have hi : x.1 / p < p := Nat.div_lt_of_lt_mul x.2
    have hj : x.1 % p < p := Nat.mod_lt x.1 (by wr_omega)
    have hsl := agSlot_lt hi hj
    wr_set sl := agSlot p (x.1 / p) (x.1 % p)
    wr_set sidx := selIdx.getD sl 0
    wr_set lf := sLeaf.getD sidx 0
    have hlf : lf < numY := hleaf_lt x
    have hbox := agCoordY_box hlf
    have ⟨_, hr_eq, hc_eq⟩ := hattProps lf hlf
    change agCellY h p lf ∈ Mgrid.branch.getD x.1 []
    rw [hMgrid_get x.1 x.2]
    rcases (hselOk sl hsl).2 with ⟨htr0, hr_sel⟩ | ⟨htr1, hc_sel⟩
    · have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (c₁ := mgn) (c₂ := q - 1 - mgn)
        (tr := tr) (R := selRows) (i := x.1 / p) (j := x.1 % p) (c := (agCoordY h p lf).2) (by wr_omega) (by wr_omega)
      have heq : agOrientCell q tr (selRows.getD sl 0) (agCoordY h p lf).2 = agCellY h p lf := by
        unfold agOrientCell agCellY; rw [htr0, ← hr_sel, hr_eq]; simp [q]
      rwa [← heq]
    · have hmem := explicitBranchCells_mem_mark (q := q) (p := p) (c₁ := mgn) (c₂ := q - 1 - mgn)
        (tr := tr) (R := selRows) (i := x.1 / p) (j := x.1 % p) (c := (agCoordY h p lf).1) (by wr_omega) (by wr_omega)
      have heq : agOrientCell q tr (selRows.getD sl 0) (agCoordY h p lf).1 = agCellY h p lf := by
        unfold agOrientCell agCellY; rw [htr1, ← hc_sel, hc_eq]; simp [q]
      rwa [← heq]
  let star := agStarOf T₀ G.n p attArr sLeaf sChild selIdx
  have hstar_nd : ∀ x, (star x).Nodup := by
    intro x; dsimp only [star, agStarOf]
    wr_set sl := agSlot p (x.1 / p) (x.1 % p)
    have hsl := agSlot_lt (Nat.div_lt_of_lt_mul x.2) (Nat.mod_lt x.1 (by wr_omega))
    have hst := hstarVal.2.2.2.1 _ (hselOk sl hsl).1
    split_ifs with hch
    · exact List.nodup_nil
    · rcases hst.2 with ⟨hch', _⟩ | ⟨_, hanc⟩
      · exact (hch hch').elim
      · have hatt_mem : attArr.getD (sLeaf.getD (selIdx.getD sl 0) 0) 0 ∈ T₀.nodes := by
          rw [hT₀_nodes, List.mem_toFinset, (hattProps _ hst.1).1]
          exact (agAttachVert_spec hG hM hinLen hinIff hst.1).1
        exact pathUp_nodup T₀ hatt_mem hanc
  have hstar_sub : ∀ x, ∀ w ∈ star x, w ∈ M.branchSet (q * q) ∧ w ≠ u := by
    intro x w hw; dsimp only [star, agStarOf] at hw
    wr_set sl := agSlot p (x.1 / p) (x.1 % p)
    have hsl := agSlot_lt (Nat.div_lt_of_lt_mul x.2) (Nat.mod_lt x.1 (by wr_omega))
    have hst := hstarVal.2.2.2.1 _ (hselOk sl hsl).1
    split_ifs at hw with hch
    · simp at hw
    · rcases hst.2 with ⟨hch', _⟩ | ⟨hch_ch, hanc⟩
      · exact (hch hch').elim
      · have hatt_mem : attArr.getD (sLeaf.getD (selIdx.getD sl 0) 0) 0 ∈ T₀.nodes := by
          rw [hT₀_nodes, List.mem_toFinset, (hattProps _ hst.1).1]
          exact (agAttachVert_spec hG hM hinLen hinIff hst.1).1
        have hsub := ((pathUp_props_full T₀ hatt_mem hanc).2.2.2.2.1 w hw).1
        have hwT : w ∈ T₀.nodes := ((T₀.mem_subtree_iff).mp hsub).1
        refine ⟨List.mem_toFinset.mp (hT₀_nodes ▸ hwT), fun hEq => ?_⟩
        subst hEq; exact T₀.not_mem_subtree_child hch_ch hsub
  have hstar_disj : ∀ x₁ x₂, x₁ ≠ x₂ → ∀ w, w ∈ star x₁ → w ∉ star x₂ := by
    intro x₁ x₂ hne w hw1 hw2
    dsimp only [star, agStarOf] at hw1 hw2
    have hsl1 := agSlot_lt (Nat.div_lt_of_lt_mul x₁.2) (Nat.mod_lt x₁.1 (by wr_omega))
    have hsl2 := agSlot_lt (Nat.div_lt_of_lt_mul x₂.2) (Nat.mod_lt x₂.1 (by wr_omega))
    have hsl_ne : agSlot p (x₁.1 / p) (x₁.1 % p) ≠ agSlot p (x₂.1 / p) (x₂.1 % p) := fun hEq => by
      have ⟨e1, e2⟩ := agSlot_inj (Nat.div_lt_of_lt_mul x₁.2) (Nat.mod_lt x₁.1 (by wr_omega))
        (Nat.div_lt_of_lt_mul x₂.2) (Nat.mod_lt x₂.1 (by wr_omega)) hEq
      exact hne (Fin.ext (by rw [← Nat.div_add_mod x₁.1 p, ← Nat.div_add_mod x₂.1 p, e1, e2]))
    have hs1 := (hselOk _ hsl1).1; have hs2 := (hselOk _ hsl2).1
    have hs_ne := hselInj _ hsl1 _ hsl2 hsl_ne
    have hst1 := hstarVal.2.2.2.1 _ hs1; have hst2 := hstarVal.2.2.2.1 _ hs2
    split_ifs at hw1 with hc1
    · simp at hw1
    · split_ifs at hw2 with hc2
      · simp at hw2
      · rcases hst1.2 with ⟨hc1', _⟩ | ⟨hc1_ch, hanc1⟩
        · exact (hc1 hc1').elim
        · rcases hst2.2 with ⟨hc2', _⟩ | ⟨hc2_ch, hanc2⟩
          · exact (hc2 hc2').elim
          · have hm1 : attArr.getD (sLeaf.getD (selIdx.getD (agSlot p (x₁.1 / p) (x₁.1 % p)) 0) 0) 0 ∈ T₀.nodes := by
              rw [hT₀_nodes, List.mem_toFinset, (hattProps _ hst1.1).1]
              exact (agAttachVert_spec hG hM hinLen hinIff hst1.1).1
            have hm2 : attArr.getD (sLeaf.getD (selIdx.getD (agSlot p (x₂.1 / p) (x₂.1 % p)) 0) 0) 0 ∈ T₀.nodes := by
              rw [hT₀_nodes, List.mem_toFinset, (hattProps _ hst2.1).1]
              exact (agAttachVert_spec hG hM hinLen hinIff hst2.1).1
            have hsub1 := ((pathUp_props_full T₀ hm1 hanc1).2.2.2.2.1 w hw1).1
            have hsub2 := ((pathUp_props_full T₀ hm2 hanc2).2.2.2.2.1 w hw2).1
            have hc1_lt : sChild.getD (selIdx.getD (agSlot p (x₁.1 / p) (x₁.1 % p)) 0) 0 < G.n := by
              have hmem := ((T₀.mem_children_iff).mp hc1_ch).1
              exact hM.2.2.1 (q * q) (Nat.lt_succ_self _) _ (List.mem_toFinset.mp (hT₀_nodes ▸ hmem))
            have hc2_lt : sChild.getD (selIdx.getD (agSlot p (x₂.1 / p) (x₂.1 % p)) 0) 0 < G.n := by
              have hmem := ((T₀.mem_children_iff).mp hc2_ch).1
              exact hM.2.2.1 (q * q) (Nat.lt_succ_self _) _ (List.mem_toFinset.mp (hT₀_nodes ▸ hmem))
            have hch_ne := (hstarVal.2.2.2.2 _ hs1 _ hs2 hs_ne).2 hc1_lt hc2_lt
            exact Finset.disjoint_left.mp (T₀.subtree_child_disjoint hc1_ch hc2_ch hch_ne) hsub1 hsub2
  have hstar_conn : ∀ x, G.IsConnectedSet ({v | v ∈ star x} ∪ M.branchSet (cell x).1) := by
    intro x; dsimp only [star, agStarOf]
    wr_set sl := agSlot p (x.1 / p) (x.1 % p)
    have hsl := agSlot_lt (Nat.div_lt_of_lt_mul x.2) (Nat.mod_lt x.1 (by wr_omega))
    have hst := hstarVal.2.2.2.1 _ (hselOk sl hsl).1
    have hcell_c := hM.2.2.2.1 (cell x).1 (Nat.lt_succ_of_lt (cell x).2)
    split_ifs with hch
    · simpa using hcell_c
    · rcases hst.2 with ⟨hch', _⟩ | ⟨_, hanc⟩
      · exact (hch hch').elim
      · have hatt_eq := (hattProps _ hst.1).1
        have hspec := agAttachVert_spec hG hM hinLen hinIff hst.1
        have hatt_mem : attArr.getD (sLeaf.getD (selIdx.getD sl 0) 0) 0 ∈ T₀.nodes := by
          rw [hT₀_nodes, List.mem_toFinset, hatt_eq]; exact hspec.1
        obtain ⟨hneP, _, hheadP, _, _, hstepP⟩ := pathUp_props_full T₀ hatt_mem hanc
        have hP_conn : G.IsConnectedSet {v | v ∈ T₀.pathUp (sChild.getD (selIdx.getD sl 0) 0) (attArr.getD (sLeaf.getD (selIdx.getD sl 0) 0) 0)} := by
          apply isConnectedSet_of_chain hneP
          intro idx hidx
          obtain ⟨hm, hne, hpar⟩ := hstepP idx hidx
          rw [← hpar]; exact hT₀_adj _ hm hne
        obtain ⟨z, hz_mem, hz_adj⟩ := hspec.2.2
        rw [← hatt_eq] at hz_adj
        exact isConnectedSet_union_of_adj hP_conn hcell_c (List.mem_of_head? hheadP) hz_mem hz_adj
  have hstar_uadj : ∀ x, ∃ v ∈ {v | v ∈ star x} ∪ M.branchSet (cell x).1, G.adj.Adj u v := by
    intro x; dsimp only [star, agStarOf]
    wr_set sl := agSlot p (x.1 / p) (x.1 % p)
    have hsl := agSlot_lt (Nat.div_lt_of_lt_mul x.2) (Nat.mod_lt x.1 (by wr_omega))
    have hst := hstarVal.2.2.2.1 _ (hselOk sl hsl).1
    have hatt_eq := (hattProps _ hst.1).1
    have hspec := agAttachVert_spec hG hM hinLen hinIff hst.1
    split_ifs with hch
    · rcases hst.2 with ⟨_, hatt_u⟩ | ⟨hch_ch, _⟩
      · obtain ⟨z, hz_mem, hz_adj⟩ := hspec.2.2
        rw [← hatt_eq, hatt_u] at hz_adj
        exact ⟨z, Or.inr hz_mem, hz_adj⟩
      · have hlt : sChild.getD (selIdx.getD sl 0) 0 < G.n := by
          have hm := ((T₀.mem_children_iff).mp hch_ch).1
          exact hM.2.2.1 (q * q) (Nat.lt_succ_self _) _ (List.mem_toFinset.mp (hT₀_nodes ▸ hm))
        wr_omega
    · rcases hst.2 with ⟨hch', _⟩ | ⟨hch_ch, hanc⟩
      · exact (hch hch').elim
      · have hatt_mem : attArr.getD (sLeaf.getD (selIdx.getD sl 0) 0) 0 ∈ T₀.nodes := by
          rw [hT₀_nodes, List.mem_toFinset, hatt_eq]; exact hspec.1
        have hlast := (pathUp_props_full T₀ hatt_mem hanc).2.2.2.1
        obtain ⟨hm, hne, hpar⟩ := (T₀.mem_children_iff).mp hch_ch
        have hadj := hT₀_adj _ hm hne
        rw [hpar] at hadj
        exact ⟨sChild.getD (selIdx.getD sl 0) 0, Or.inl (List.mem_of_getLast? hlast), hadj.symm⟩
  obtain ⟨hTop, hM'nd, hM'flat⟩ := explicitTopApexModel_spec hM hu_br hM_nd hMgrid hMgrid_nd cell hcell_in
    star hstar_nd hstar_sub hstar_disj hstar_conn hstar_uadj
  have hMgL : Mgrid.branch.length = p * p := hMgrid.1
  have hgrid_flat : Mgrid.branch.flatten.length ≤ q * q := by
    have hnd : Mgrid.branch.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · rcases List.getElem_of_mem hl with ⟨x, hx, rfl⟩
        have hx' : x < p * p := by rw [← hMgL]; exact hx
        have := hMgrid_nd x hx'; rwa [List.getD_eq_getElem _ _ hx] at this
      · rw [List.pairwise_iff_getElem]
        intro x₁ x₂ hx₁ hx₂ hlt v hv1 hv2
        have hx₁' : x₁ < p * p := by rw [← hMgL]; exact hx₁
        have hx₂' : x₂ < p * p := by rw [← hMgL]; exact hx₂
        exact Set.disjoint_left.mp (hMgrid.2.2.2.2.1 x₁ hx₁' x₂ hx₂' (Nat.ne_of_lt hlt))
          (by change v ∈ Mgrid.branch.getD x₁ []; rwa [List.getD_eq_getElem _ _ hx₁])
          (by change v ∈ Mgrid.branch.getD x₂ []; rwa [List.getD_eq_getElem _ _ hx₂])
    have hsub : Mgrid.branch.flatten.toFinset ⊆ Finset.range (q * q) := by
      intro v hv
      rcases List.mem_flatten.mp (List.mem_toFinset.mp hv) with ⟨l, hl, hvl⟩
      rcases List.getElem_of_mem hl with ⟨x, hx, rfl⟩
      have hx' : x < p * p := by rw [← hMgL]; exact hx
      exact Finset.mem_range.mpr (hMgrid.2.2.1 x hx' v
        (by change v ∈ Mgrid.branch.getD x []; rwa [List.getD_eq_getElem _ _ hx]))
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_card hsub).trans (by simp)
  exact ⟨hTop, hM'nd, hM'flat, hgrid_flat⟩

/-! ## Section 2: Phase 2 Word-RAM emission procedures (`agEmitMod`) -/

/-! ### Procedure 2.1: `agAppendCell` -/

/-- Append `M.branch[agOrientCell q tr r c]` to `outAddr[pos ..]` via `copySliceP` and return `pos'`. -/
wram_def agAppendCell (copySliceP : ℕ) (brOff, brVerts, q, tr, r, c, outAddr, pos) {
  y := 0
  if tr == 0 {
    y := r * q + c
  } else {
    y := c * q + r
  }
  st := mem[brOff + y]
  len := mem[brOff + y + 1] - st
  x := copySliceP(brVerts, st, outAddr, pos, len)
  return pos + len
}

def agAppendCellSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, q, tr, r, c, outBase, pref) args =>
    let y := agOrientCell q tr r c
    let emitted := M.branch.getD y []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, r, c, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ r < q ∧ c < q ∧
      pref.length + emitted.length ≤ outBase.length ∧
      q * q + 2 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, q, tr, r, c, outBase, pref) args res =>
    let y := agOrientCell q tr r c
    let emitted := M.branch.getD y []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, r, c, outAddr, pref.length] ∧
      res = pref.length + emitted.length⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr ((pref ++ emitted) ++ outBase.drop (pref.length + emitted.length))

def agAppendCellCost (len : ℕ) : ℕ := 25 * len + 60

theorem agAppendCell_meets {w : ℕ} {prog : Program} {f copySliceP : ℕ}
    (hp : prog.procs[f]? = some (agAppendCell copySliceP))
    (hcopy : Meets w prog copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w prog f ((agAppendCellSpec w).withCost fun x _ =>
      agAppendCellCost (x.1.branch.getD (agOrientCell x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) []).length) := by
  sep_enter ⟨M, q, tr, r, c, outBase, pref⟩ with htr hr hc hfit hqW houtW hw1
  wr_set fB : ℕ → List ℕ := fun i => M.branch.getD i []
  have hoff_len : (offsets (q * q + 1) fB).length = q * q + 2 := length_offsets (q * q + 1) fB
  have htarg_len : (targets (q * q + 1) fB).length = start fB (q * q + 1) := length_targets (q * q + 1) fB
  have hout_len : (pref ++ outBase.drop pref.length).length = outBase.length := by
    rw [List.length_append, List.length_drop]; wr_omega
  have hfit_fb : pref.length + (fB (agOrientCell q tr r c)).length ≤ (pref ++ outBase.drop pref.length).length := by
    dsimp only [fB]; wr_omega
  have hylt : agOrientCell q tr r c < q * q := by
    unfold agOrientCell; split_ifs
    · exact gridVertex_lt hr hc
    · exact gridVertex_lt hc hr
  have hy_lt1 : agOrientCell q tr r c < q * q + 1 := Nat.lt_succ_of_lt hylt
  have hsm := start_mono fB (show agOrientCell q tr r c + 1 ≤ q * q + 1 by wr_omega)
  have hss := start_succ fB (agOrientCell q tr r c)
  have hO0 : (offsets (q * q + 1) fB)[agOrientCell q tr r c]'(by wr_omega) = start fB (agOrientCell q tr r c) := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD fB (by wr_omega)]
  have hO1 : (offsets (q * q + 1) fB)[agOrientCell q tr r c + 1]'(by wr_omega) =
      start fB (agOrientCell q tr r c) + (fB (agOrientCell q tr r c)).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD fB (by wr_omega), hss]
  have hrq_lt : r * q + c < q * q := gridVertex_lt hr hc
  have hcq_lt : c * q + r < q * q := gridVertex_lt hc hr
  have hrq_le : r * q ≤ r * q + c := Nat.le_add_right _ _
  have hcq_le : c * q ≤ c * q + r := Nat.le_add_right _ _
  sep_step -- y := 0
  sep_step -- if tr == 0
  · have htr0 : tr = 0 := by wr_omega
    have hy_eq : r * q + c = agOrientCell q tr r c := by simp [agOrientCell, gridVertex, htr0]
    sep_step -- y := r * q + c
    have hy_v : y = agOrientCell q tr r c := by rw [hy]; exact hy_eq
    clear hy; subst y
    sep_step -- st
    have hst_v : st = start fB (agOrientCell q tr r c) := by rw [hst, hO0]
    clear hst; subst st
    sep_step -- len
    have hlen_v : len = (fB (agOrientCell q tr r c)).length := by rw [hlen, hO1]; wr_omega
    clear hlen; subst len
    sep_step from (targets (q * q + 1) fB, pref ++ outBase.drop pref.length,
      start fB (agOrientCell q tr r c), pref.length, (fB (agOrientCell q tr r c)).length)
    have hslice := ag_targets_slice_eq (K := q * q + 1) (f := fB) hy_lt1
    have hout_eq : (pref ++ outBase.drop pref.length).take pref.length ++
        (((targets (q * q + 1) fB).drop (start fB (agOrientCell q tr r c))).take (fB (agOrientCell q tr r c)).length ++
          (pref ++ outBase.drop pref.length).drop (pref.length + (fB (agOrientCell q tr r c)).length)) =
        (pref ++ fB (agOrientCell q tr r c)) ++ outBase.drop (pref.length + (fB (agOrientCell q tr r c)).length) := by
      rw [ag_list_copySlice_prefix_end, hslice]
    sep_apply (congrArg (Assn.list outAddr) hout_eq)
    have hfit_w : pref.length + (fB (agOrientCell q tr r c)).length < 2 ^ w := by dsimp only [fB]; wr_omega
    sep_step -- return pos + len
    unfold agAppendCellCost; dsimp only [fB]; push_cast; wr_omega
  · have htr1 : tr = 1 := by wr_omega
    have hy_eq : c * q + r = agOrientCell q tr r c := by simp [agOrientCell, gridVertex, htr1]
    sep_step -- y := c * q + r
    have hy_v : y = agOrientCell q tr r c := by rw [hy]; exact hy_eq
    clear hy; subst y
    sep_step -- st
    have hst_v : st = start fB (agOrientCell q tr r c) := by rw [hst, hO0]
    clear hst; subst st
    sep_step -- len
    have hlen_v : len = (fB (agOrientCell q tr r c)).length := by rw [hlen, hO1]; wr_omega
    clear hlen; subst len
    sep_step from (targets (q * q + 1) fB, pref ++ outBase.drop pref.length,
      start fB (agOrientCell q tr r c), pref.length, (fB (agOrientCell q tr r c)).length)
    have hslice := ag_targets_slice_eq (K := q * q + 1) (f := fB) hy_lt1
    have hout_eq : (pref ++ outBase.drop pref.length).take pref.length ++
        (((targets (q * q + 1) fB).drop (start fB (agOrientCell q tr r c))).take (fB (agOrientCell q tr r c)).length ++
          (pref ++ outBase.drop pref.length).drop (pref.length + (fB (agOrientCell q tr r c)).length)) =
        (pref ++ fB (agOrientCell q tr r c)) ++ outBase.drop (pref.length + (fB (agOrientCell q tr r c)).length) := by
      rw [ag_list_copySlice_prefix_end, hslice]
    sep_apply (congrArg (Assn.list outAddr) hout_eq)
    have hfit_w : pref.length + (fB (agOrientCell q tr r c)).length < 2 ^ w := by dsimp only [fB]; wr_omega
    sep_step -- return pos + len
    unfold agAppendCellCost; dsimp only [fB]; push_cast; wr_omega

/-! ### Procedure 2.2: `agEmitHorizSeg` -/

/-- Horizontal segment coordinates: `count` cells along `row` starting at `colStart` moving `+1` (`dir = 0`)
or `-1` (`dir ≠ 0`). -/
def agHorizSegCoords (row colStart count dir : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun t => (row, if dir = 0 then colStart + t else colStart - t)

/-- Append all `M.branch` vertices for `agHorizSegCoords row colStart count dir`. -/
wram_def agEmitHorizSeg (appendCellP : ℕ) (brOff, brVerts, q, tr, row, colStart, count, dir, outAddr, pos) {
  t := 0
  col := 0
  while t < count {
    if dir == 0 {
      col := colStart + t
    } else {
      col := colStart - t
    }
    pos := appendCellP(brOff, brVerts, q, tr, row, col, outAddr, pos)
    t := t + 1
  }
  return pos
}

def agEmitHorizSegSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, q, tr, row, colStart, count, dir, outBase, pref) args =>
    let segVerts := (agHorizSegCoords row colStart count dir).flatMap fun rc =>
      M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, row, colStart, count, dir, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ (dir = 0 ∨ dir = 1) ∧ row < q ∧
      (∀ t < count, (if dir = 0 then colStart + t else colStart - t) < q) ∧
      (dir = 1 → ∀ t < count, t ≤ colStart) ∧
      pref.length + segVerts.length ≤ outBase.length ∧
      q * q + 2 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, q, tr, row, colStart, count, dir, outBase, pref) args res =>
    let segVerts := (agHorizSegCoords row colStart count dir).flatMap fun rc =>
      M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, row, colStart, count, dir, outAddr, pref.length] ∧
      res = pref.length + segVerts.length⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr ((pref ++ segVerts) ++ outBase.drop (pref.length + segVerts.length))

def agEmitHorizSegCost (emittedLen count : ℕ) : ℕ := 25 * emittedLen + 95 * count + 40

set_option maxHeartbeats 800000 in
theorem agEmitHorizSeg_meets {w : ℕ} {prog : Program} {f appendCellP : ℕ}
    (hp : prog.procs[f]? = some (agEmitHorizSeg appendCellP))
    (happ : Meets w prog appendCellP ((agAppendCellSpec w).withCost fun x _ =>
      agAppendCellCost (x.1.branch.getD (agOrientCell x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) []).length)) :
    Meets w prog f ((agEmitHorizSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let row := x.2.2.2.1; let colStart := x.2.2.2.2.1
      let count := x.2.2.2.2.2.1; let dir := x.2.2.2.2.2.2.1
      agEmitHorizSegCost
        ((agHorizSegCoords row colStart count dir).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count) := by
  sep_enter ⟨M, q, tr, row, colStart, count, dir, outBase, pref⟩
    with htr hdir hrow hcol hsub hfit hqW houtW hw1
  let cellV : ℕ → List ℕ := fun t =>
    M.branch.getD (agOrientCell q tr row (if dir = 0 then colStart + t else colStart - t)) []
  let prefOf : ℕ → List ℕ := fun t => (List.range t).flatMap cellV
  let remOf : ℕ → ℕ := fun t => ((List.range count).drop t).flatMap cellV |>.length
  have hseg_eq : (agHorizSegCoords row colStart count dir).flatMap
      (fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) = prefOf count := by
    simp [agHorizSegCoords, prefOf, cellV, List.flatMap_map]
  have hpref_succ : ∀ t, prefOf (t + 1) = prefOf t ++ cellV t := fun t => by
    simp [prefOf, List.range_succ]
  have hrem_add : ∀ t ≤ count, (prefOf t).length + remOf t = (prefOf count).length := fun t ht => by
    dsimp only [prefOf, remOf]
    conv_rhs => rw [ag_range_split ht]
    simp
  have hrem_split : ∀ t < count, remOf t = (cellV t).length + remOf (t + 1) := fun t ht => by
    dsimp only [remOf]
    have hd : (List.range count).drop t = t :: (List.range count).drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; wr_omega), List.getElem_range]
    rw [hd, List.flatMap_cons, List.length_append]
  have hrem_0 : remOf 0 = (prefOf count).length := by simp [remOf, prefOf]
  sep_step; sep_step -- t := 0, col := 0
  have hentry_out : pref ++ outBase.drop pref.length =
      (pref ++ prefOf 0) ++ outBase.drop (pref ++ prefOf 0).length := by simp [prefOf]
  sep_apply (congrArg (Assn.list outAddr) hentry_out)
  sep_while
    (fun (st : ℕ × ℕ) =>
      let t := st.1; let col_ := st.2
      ⟨[brOff, brVerts, q, tr, row, colStart, count, dir, outAddr, (pref ++ prefOf t).length, t, col_],
       t ≤ count,
       25 * remOf t + 95 * (count - t) + 15,
       [Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []),
        Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []),
        Assn.list outAddr ((pref ++ prefOf t) ++ outBase.drop (pref ++ prefOf t).length)]⟩)
    (fun st => count - st.1)
    from (0, 0)
    with ⟨t, col_⟩
  · have ht_lt : t < count := by wr_omega
    have hrem_sp := hrem_split t ht_lt
    have hrem_a := hrem_add t (by wr_omega)
    have hfit_step : (pref ++ prefOf t).length + (cellV t).length ≤ outBase.length := by
      rw [List.length_append]; rw [hseg_eq] at hfit; wr_omega
    have hcol_lt := hcol t ht_lt
    sep_step -- if dir == 0
    · have hdir0 : dir = 0 := by wr_omega
      have hcol_lt0 : colStart + t < q := by simpa [hdir0] using hcol_lt
      sep_step -- col := colStart + t
      have hcell_eq : M.branch.getD (agOrientCell q tr row (colStart + t)) [] = cellV t := by
        simp [cellV, hdir0]
      have hfit0 : (pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart + t)) []).length ≤ outBase.length := by
        rw [hcell_eq]; exact hfit_step
      sep_step from (M, q, tr, row, colStart + t, outBase, pref ++ prefOf t)
      have hout_step : ((pref ++ prefOf t) ++ M.branch.getD (agOrientCell q tr row (colStart + t)) []) ++
          outBase.drop ((pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart + t)) []).length) =
          (pref ++ prefOf (t + 1)) ++ outBase.drop (pref ++ prefOf (t + 1)).length := by
        simp only [hcell_eq, hpref_succ, List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hout_step)
      have hpos_step : (pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart + t)) []).length =
          (pref ++ prefOf (t + 1)).length := by
        rw [hcell_eq, List.length_append, List.length_append, hpref_succ, List.length_append, Nat.add_assoc]
      sep_run
      unfold agAppendCellCost; rw [hcell_eq]; push_cast; wr_omega
    · have hdir1 : dir = 1 := by wr_omega
      have hcol_lt1 : colStart - t < q := by simpa [hdir1] using hcol_lt
      have hle_t : t ≤ colStart := hsub hdir1 t ht_lt
      sep_step -- col := colStart - t
      have hcell_eq : M.branch.getD (agOrientCell q tr row (colStart - t)) [] = cellV t := by
        simp [cellV, hdir1]
      have hfit1 : (pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart - t)) []).length ≤ outBase.length := by
        rw [hcell_eq]; exact hfit_step
      sep_step from (M, q, tr, row, colStart - t, outBase, pref ++ prefOf t)
      have hout_step : ((pref ++ prefOf t) ++ M.branch.getD (agOrientCell q tr row (colStart - t)) []) ++
          outBase.drop ((pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart - t)) []).length) =
          (pref ++ prefOf (t + 1)) ++ outBase.drop (pref ++ prefOf (t + 1)).length := by
        simp only [hcell_eq, hpref_succ, List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hout_step)
      have hpos_step : (pref ++ prefOf t).length + (M.branch.getD (agOrientCell q tr row (colStart - t)) []).length =
          (pref ++ prefOf (t + 1)).length := by
        rw [hcell_eq, List.length_append, List.length_append, hpref_succ, List.length_append, Nat.add_assoc]
      sep_run
      unfold agAppendCellCost; rw [hcell_eq]; push_cast; wr_omega
  · have ht_eq : t = count := by wr_omega
    subst t
    have hfin_out : (pref ++ prefOf count) ++ outBase.drop (pref ++ prefOf count).length =
        (pref ++ (agHorizSegCoords row colStart count dir).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) ++
        outBase.drop (pref.length + ((agHorizSegCoords row colStart count dir).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length) := by
      rw [hseg_eq, List.length_append]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    rw [List.length_append, hseg_eq]
  · unfold agEmitHorizSegCost; rw [hseg_eq, hrem_0]; push_cast; wr_omega
  · simp [prefOf]

/-! ### Procedure 2.3: `agEmitVertSeg` -/

/-- Vertical segment coordinates: `count` cells along `col` from `rowStart` downward. -/
def agVertSegCoords (rowStart col count : ℕ) : List (ℕ × ℕ) :=
  (List.range count).map fun t => (rowStart + t, col)

/-- Append all `M.branch` vertices for `agVertSegCoords rowStart col count`. -/
wram_def agEmitVertSeg (appendCellP : ℕ) (brOff, brVerts, q, tr, rowStart, col, count, outAddr, pos) {
  t := 0
  while t < count {
    pos := appendCellP(brOff, brVerts, q, tr, rowStart + t, col, outAddr, pos)
    t := t + 1
  }
  return pos
}

def agEmitVertSegSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, q, tr, rowStart, col, count, outBase, pref) args =>
    let segVerts := (agVertSegCoords rowStart col count).flatMap fun rc =>
      M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, rowStart, col, count, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ col < q ∧
      (∀ t < count, rowStart + t < q) ∧
      pref.length + segVerts.length ≤ outBase.length ∧
      q * q + 2 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, q, tr, rowStart, col, count, outBase, pref) args res =>
    let segVerts := (agVertSegCoords rowStart col count).flatMap fun rc =>
      M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, q, tr, rowStart, col, count, outAddr, pref.length] ∧
      res = pref.length + segVerts.length⌝ *
      Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []) *
      Assn.list outAddr ((pref ++ segVerts) ++ outBase.drop (pref.length + segVerts.length))

def agEmitVertSegCost (emittedLen count : ℕ) : ℕ := 25 * emittedLen + 90 * count + 40

set_option maxHeartbeats 800000 in
theorem agEmitVertSeg_meets {w : ℕ} {prog : Program} {f appendCellP : ℕ}
    (hp : prog.procs[f]? = some (agEmitVertSeg appendCellP))
    (happ : Meets w prog appendCellP ((agAppendCellSpec w).withCost fun x _ =>
      agAppendCellCost (x.1.branch.getD (agOrientCell x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1) []).length)) :
    Meets w prog f ((agEmitVertSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let rowStart := x.2.2.2.1; let col := x.2.2.2.2.1; let count := x.2.2.2.2.2.1
      agEmitVertSegCost
        ((agVertSegCoords rowStart col count).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count) := by
  sep_enter ⟨M, q, tr, rowStart, col, count, outBase, pref⟩
    with htr hcol hrow hfit hqW houtW hw1
  let cellV : ℕ → List ℕ := fun t => M.branch.getD (agOrientCell q tr (rowStart + t) col) []
  let prefOf : ℕ → List ℕ := fun t => (List.range t).flatMap cellV
  let remOf : ℕ → ℕ := fun t => ((List.range count).drop t).flatMap cellV |>.length
  have hseg_eq : (agVertSegCoords rowStart col count).flatMap
      (fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) = prefOf count := by
    simp [agVertSegCoords, prefOf, cellV, List.flatMap_map]
  have hpref_succ : ∀ t, prefOf (t + 1) = prefOf t ++ cellV t := fun t => by
    simp [prefOf, List.range_succ]
  have hrem_add : ∀ t ≤ count, (prefOf t).length + remOf t = (prefOf count).length := fun t ht => by
    dsimp only [prefOf, remOf]
    conv_rhs => rw [ag_range_split ht]
    simp
  have hrem_split : ∀ t < count, remOf t = (cellV t).length + remOf (t + 1) := fun t ht => by
    dsimp only [remOf]
    have hd : (List.range count).drop t = t :: (List.range count).drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; wr_omega), List.getElem_range]
    rw [hd, List.flatMap_cons, List.length_append]
  have hrem_0 : remOf 0 = (prefOf count).length := by simp [remOf, prefOf]
  sep_step -- t := 0
  have hentry_out : pref ++ outBase.drop pref.length =
      (pref ++ prefOf 0) ++ outBase.drop (pref ++ prefOf 0).length := by simp [prefOf]
  sep_apply (congrArg (Assn.list outAddr) hentry_out)
  sep_while
    (fun (t : ℕ) =>
      ⟨[brOff, brVerts, q, tr, rowStart, col, count, outAddr, (pref ++ prefOf t).length, t],
       t ≤ count,
       25 * remOf t + 90 * (count - t) + 15,
       [Assn.list brOff (offsets (q * q + 1) fun i => M.branch.getD i []),
        Assn.list brVerts (targets (q * q + 1) fun i => M.branch.getD i []),
        Assn.list outAddr ((pref ++ prefOf t) ++ outBase.drop (pref ++ prefOf t).length)]⟩)
    (fun t => count - t)
    from 0
    with t
  · have ht_lt : t < count := by wr_omega
    have hrem_sp := hrem_split t ht_lt
    have hrem_a := hrem_add t (by wr_omega)
    have hfit_step : (pref ++ prefOf t).length + (cellV t).length ≤ outBase.length := by
      rw [List.length_append]; rw [hseg_eq] at hfit; wr_omega
    have hrow_t := hrow t ht_lt
    sep_step from (M, q, tr, rowStart + t, col, outBase, pref ++ prefOf t)
    have hout_step : ((pref ++ prefOf t) ++ cellV t) ++
        outBase.drop ((pref ++ prefOf t).length + (cellV t).length) =
        (pref ++ prefOf (t + 1)) ++ outBase.drop (pref ++ prefOf (t + 1)).length := by
      simp only [hpref_succ, List.append_assoc, List.length_append, Nat.add_assoc]
    sep_apply (congrArg (Assn.list outAddr) hout_step)
    have hpos_step : (pref ++ prefOf t).length + (cellV t).length = (pref ++ prefOf (t + 1)).length := by
      rw [List.length_append, List.length_append, hpref_succ, List.length_append, Nat.add_assoc]
    sep_run
    unfold agAppendCellCost; dsimp only [cellV] at *; push_cast; wr_omega
  · have ht_eq : t = count := by wr_omega
    subst t
    have hfin_out : (pref ++ prefOf count) ++ outBase.drop (pref ++ prefOf count).length =
        (pref ++ (agVertSegCoords rowStart col count).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) ++
        outBase.drop (pref.length + ((agVertSegCoords rowStart col count).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length) := by
      rw [hseg_eq, List.length_append]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    rw [List.length_append, hseg_eq]
  · unfold agEmitVertSegCost; rw [hseg_eq, hrem_0]; push_cast; wr_omega
  · simp [prefOf]

/-! ### Procedure 2.4: `agEmitStem` and `agEmitUTurn` -/

/-- Pure stem coordinate list for branch `(i, j)` (`kPos = agPos p i j`). -/
def agStemCoords (p c1 : ℕ) (R : List ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  let kPos := agPos p i j
  let sl := i * p + kPos
  let a := R.getD sl 0
  if kPos + 1 < p then agVertSegCoords (a + 1) c1 (R.getD (sl + 1) 0 - 1 - a) else []

/-- Pure U-turn coordinate list for branch `(i, j)` (`kPos = agPos p i j`). -/
def agUTurnCoords (p c1 c2 : ℕ) (R : List ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  let kPos := agPos p i j
  let sl := i * p + kPos
  let a := R.getD sl 0
  if i + 1 < p then
    let b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
    let d := p - kPos
    if i % 2 = 0 then
      agHorizSegCoords a (c2 + 1) d 0 ++
      agVertSegCoords (a + 1) (c2 + d) (b - a) ++
      agHorizSegCoords b (c2 + d - 1) (d - 1) 1
    else
      agHorizSegCoords a (c1 - 1) d 1 ++
      agVertSegCoords (a + 1) (c1 - d) (b - a) ++
      agHorizSegCoords b (c1 - d + 1) (d - 1) 0
  else []

lemma explicitBranchCoords_split (p c1 c2 : ℕ) (R : List ℕ) (i j : ℕ) :
    explicitBranchCoords p c1 c2 R i j =
      agHorizSegCoords (R.getD (i * p + agPos p i j) 0) c1 (c2 + 1 - c1) 0 ++
      agStemCoords p c1 R i j ++
      agUTurnCoords p c1 c2 R i j := by
  unfold explicitBranchCoords agStemCoords agUTurnCoords
  dsimp only
  simp [agHorizSegCoords, agVertSegCoords]

/-- Append the vertical stem of branch `(i, j)` if `kPos + 1 < p`. -/
wram_def agEmitStem (vSegP : ℕ) (brOff, brVerts, selRows, p, q, c1, tr, sl, kPos, a, outAddr, pos) {
  if kPos + 1 < p {
    aNext := mem[selRows + sl + 1]
    pos := vSegP(brOff, brVerts, q, tr, a + 1, c1, aNext - 1 - a, outAddr, pos)
  }
  return pos
}

def agEmitStemSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, p, q, c1, c2, tr, R, i, j, outBase, pref) args =>
    let kPos := agPos p i j
    let sl := i * p + kPos
    let a := R.getD sl 0
    let stemV := (agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, srA, p, q, c1, tr, sl, kPos, a, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ ValidMarkedRows q p c1 c2 R ∧ i < p ∧ j < p ∧
      pref.length + stemV.length ≤ outBase.length ∧
      q * q + p * p + 4 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list srA R *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, p, q, c1, _, tr, R, i, j, outBase, pref) args res =>
    let kPos := agPos p i j
    let sl := i * p + kPos
    let a := R.getD sl 0
    let stemV := (agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, srA, p, q, c1, tr, sl, kPos, a, outAddr, pref.length] ∧
      res = pref.length + stemV.length⌝ *
      Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list srA R *
      Assn.list outAddr ((pref ++ stemV) ++ outBase.drop (pref.length + stemV.length))

def agEmitStemCost (stemVLen stemCLen : ℕ) : ℕ := 25 * stemVLen + 90 * stemCLen + 90

theorem agEmitStem_meets {w : ℕ} {prog : Program} {f vSegP : ℕ}
    (hp : prog.procs[f]? = some (agEmitStem vSegP))
    (hvSeg : Meets w prog vSegP ((agEmitVertSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let rowStart := x.2.2.2.1; let col := x.2.2.2.2.1; let count := x.2.2.2.2.2.1
      agEmitVertSegCost
        ((agVertSegCoords rowStart col count).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count)) :
    Meets w prog f ((agEmitStemSpec w).withCost fun x _ =>
      let M := x.1; let p := x.2.1; let q := x.2.2.1; let c1 := x.2.2.2.1
      let tr := x.2.2.2.2.2.1; let R := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.2.2.1
      agEmitStemCost
        ((agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length
        (agStemCoords p c1 R i j).length) := by
  sep_enter ⟨M, p, q, c1, c2, tr, R, i, j, outBase, pref⟩ with htr hR hi hj hfit hqW houtW hw1
  have ⟨hp1, hpc1, hc12, hc2p, hRL, _, _⟩ := hR
  wr_set kPos := agPos p i j
  have hkPos : kPos < p := agPos_lt hj
  wr_set sl := i * p + kPos
  have hsl : sl < p * p := agSlot_lt hi hj
  wr_set a := R.getD sl 0
  have ha : a < q := validMarkedRows_getD_lt hR hsl
  sep_step -- if kPos + 1 < p
  · have hkp : kPos + 1 < p := by wr_omega
    have hsl1 : sl + 1 < p * p := by have := gridVertex_lt hi hkp; unfold gridVertex at this; wr_omega
    have haN : R.getD (sl + 1) 0 < q := validMarkedRows_getD_lt hR hsl1
    have ha_lt_aN : a < R.getD (sl + 1) 0 := validMarkedRows_lt hR (Nat.lt_succ_self _) hsl1
    have hst_eq : agStemCoords p c1 R i j = agVertSegCoords (a + 1) c1 (R.getD (sl + 1) 0 - 1 - a) := by
      simp [agStemCoords, hkp, kPos, sl, a]
    have haN_get : R[sl + 1]'(by wr_omega) = R.getD (sl + 1) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- seq_assoc
    sep_step -- aNext
    have haN_v : aNext = R.getD (sl + 1) 0 := by rw [haNext, haN_get]
    clear haNext; subst aNext
    rw [hst_eq] at hfit
    sep_step from (M, q, tr, a + 1, c1, R.getD (sl + 1) 0 - 1 - a, outBase, pref)
    have hfin_out : (pref ++ (agVertSegCoords (a + 1) c1 (R.getD (sl + 1) 0 - 1 - a)).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) ++
        outBase.drop (pref.length + ((agVertSegCoords (a + 1) c1 (R.getD (sl + 1) 0 - 1 - a)).flatMap
          fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length) =
        (pref ++ (agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) ++
        outBase.drop (pref.length + ((agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length) := by
      rw [hst_eq]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    · unfold agEmitStemCost agEmitVertSegCost
      rw [hst_eq]; simp [agVertSegCoords]; wr_omega
    · rw [hst_eq]; exact hpos
  · have hkp : ¬ kPos + 1 < p := by wr_omega
    have hst_nil : agStemCoords p c1 R i j = [] := by simp [agStemCoords, hkp, kPos]
    sep_step -- skip
    have hfin_out : pref ++ outBase.drop pref.length =
        (pref ++ (agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []) ++
        outBase.drop (pref.length + ((agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length) := by
      simp [hst_nil]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    unfold agEmitStemCost; wr_omega

/-- Append the 3-segment concentric U-turn of branch `(i, j)` if `i + 1 < p`. -/
wram_def agEmitUTurn (hSegP vSegP : ℕ)
    (brOff, brVerts, selRows, p, q, c1, c2, tr, i, kPos, parI, a, outAddr, pos) {
  if i + 1 < p {
    b := mem[selRows + (i + 1) * p + (p - 1 - kPos)]
    d := p - kPos
    if parI == 0 {
      pos := hSegP(brOff, brVerts, q, tr, a, c2 + 1, d, 0, outAddr, pos)
      pos := vSegP(brOff, brVerts, q, tr, a + 1, c2 + d, b - a, outAddr, pos)
      pos := hSegP(brOff, brVerts, q, tr, b, c2 + d - 1, d - 1, 1, outAddr, pos)
    } else {
      pos := hSegP(brOff, brVerts, q, tr, a, c1 - 1, d, 1, outAddr, pos)
      pos := vSegP(brOff, brVerts, q, tr, a + 1, c1 - d, b - a, outAddr, pos)
      pos := hSegP(brOff, brVerts, q, tr, b, c1 - d + 1, d - 1, 0, outAddr, pos)
    }
  }
  return pos
}

def agEmitUTurnSpec (w : ℕ) :
    Spec (MinorModel × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (M, p, q, c1, c2, tr, R, i, j, outBase, pref) args =>
    let kPos := agPos p i j
    let a := R.getD (i * p + kPos) 0
    let utV := (agUTurnCoords p c1 c2 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, srA, p, q, c1, c2, tr, i, kPos, i % 2, a, outAddr, pref.length] ∧
      (tr = 0 ∨ tr = 1) ∧ ValidMarkedRows q p c1 c2 R ∧ i < p ∧ j < p ∧
      pref.length + utV.length ≤ outBase.length ∧
      q * q + p * p + 4 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list srA R *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (M, p, q, c1, c2, tr, R, i, j, outBase, pref) args res =>
    let kPos := agPos p i j
    let a := R.getD (i * p + kPos) 0
    let utV := (agUTurnCoords p c1 c2 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []
    ⨆ (brOff : ℕ) (brVerts : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, srA, p, q, c1, c2, tr, i, kPos, i % 2, a, outAddr, pref.length] ∧
      res = pref.length + utV.length⌝ *
      Assn.list brOff (offsets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list brVerts (targets (q * q + 1) fun y => M.branch.getD y []) *
      Assn.list srA R *
      Assn.list outAddr ((pref ++ utV) ++ outBase.drop (pref.length + utV.length))

def agEmitUTurnCost (utVLen utCLen : ℕ) : ℕ := 25 * utVLen + 95 * utCLen + 250

set_option maxHeartbeats 800000 in
theorem agEmitUTurn_meets {w : ℕ} {prog : Program} {f hSegP vSegP : ℕ}
    (hp : prog.procs[f]? = some (agEmitUTurn hSegP vSegP))
    (hhSeg : Meets w prog hSegP ((agEmitHorizSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let row := x.2.2.2.1; let colStart := x.2.2.2.2.1
      let count := x.2.2.2.2.2.1; let dir := x.2.2.2.2.2.2.1
      agEmitHorizSegCost
        ((agHorizSegCoords row colStart count dir).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count))
    (hvSeg : Meets w prog vSegP ((agEmitVertSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let rowStart := x.2.2.2.1; let col := x.2.2.2.2.1; let count := x.2.2.2.2.2.1
      agEmitVertSegCost
        ((agVertSegCoords rowStart col count).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count)) :
    Meets w prog f ((agEmitUTurnSpec w).withCost fun x _ =>
      let M := x.1; let p := x.2.1; let q := x.2.2.1; let c1 := x.2.2.2.1; let c2 := x.2.2.2.2.1
      let tr := x.2.2.2.2.2.1; let R := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.2.2.1
      agEmitUTurnCost
        ((agUTurnCoords p c1 c2 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length
        (agUTurnCoords p c1 c2 R i j).length) := by
  sep_enter ⟨M, p, q, c1, c2, tr, R, i, j, outBase, pref⟩ with htr hR hi hj hfit hqW houtW hw1
  have ⟨hp1, hpc1, hc12, hc2p, hRL, _, _⟩ := hR
  wr_set kPos := agPos p i j
  have hkPos : kPos < p := agPos_lt hj
  wr_set sl := i * p + kPos
  have hsl : sl < p * p := agSlot_lt hi hj
  wr_set a := R.getD sl 0
  have ha : a < q := validMarkedRows_getD_lt hR hsl
  let cellF : ℕ × ℕ → List ℕ := fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []
  sep_step -- if i + 1 < p
  · have hi1 : i + 1 < p := by wr_omega
    have hslB : (i + 1) * p + (p - 1 - kPos) < p * p := gridVertex_lt hi1 (by wr_omega)
    wr_set b := R.getD ((i + 1) * p + (p - 1 - kPos)) 0
    have hb : b < q := validMarkedRows_getD_lt hR hslB
    have hab : a < b := validMarkedRows_lt hR (by
      have : sl < (i + 1) * p := by dsimp only [sl]; rw [Nat.succ_mul]; wr_omega
      wr_omega) hslB
    wr_set d0 := p - kPos
    have hb_get : R[(i + 1) * p + (p - 1 - kPos)]'(by wr_omega) = b := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmul_le : (i + 1) * p ≤ (i + 1) * p + (p - 1 - kPos) := Nat.le_add_right _ _
    sep_step; sep_step; sep_step; sep_step -- seq_assoc, b, seq_assoc, d
    have hb_v : b_1 = b := by rw [hb_1, hb_get]
    clear hb_1; subst b_1
    sep_step -- if parI == 0
    · have hev : i % 2 = 0 := by wr_omega
      wr_set u1 := agHorizSegCoords a (c2 + 1) d0 0
      wr_set u2 := agVertSegCoords (a + 1) (c2 + d0) (b - a)
      wr_set u3 := agHorizSegCoords b (c2 + d0 - 1) (d0 - 1) 1
      have hut_eq : agUTurnCoords p c1 c2 R i j = u1 ++ u2 ++ u3 := by
        simp [agUTurnCoords, hi1, hev, u1, u2, u3, kPos, sl, a, b, d0]
      have hut_flat : (agUTurnCoords p c1 c2 R i j).flatMap cellF =
          u1.flatMap cellF ++ u2.flatMap cellF ++ u3.flatMap cellF := by rw [hut_eq]; simp
      have hfit3 : pref.length + (u1.flatMap cellF).length + (u2.flatMap cellF).length + (u3.flatMap cellF).length ≤
          outBase.length := by rw [hut_flat] at hfit; simp only [List.length_append] at hfit; wr_omega
      have hu1_col : ∀ t < d0, (if (0 : ℕ) = 0 then c2 + 1 + t else c2 + 1 - t) < q := fun t ht => by simp; wr_omega
      have hu1_fit : pref.length + (u1.flatMap cellF).length ≤ outBase.length := by wr_omega
      have hu2_row : ∀ t < b - a, a + 1 + t < q := fun t ht => by wr_omega
      have hu2_fit : (pref ++ u1.flatMap cellF).length + (u2.flatMap cellF).length ≤ outBase.length := by
        rw [List.length_append]; wr_omega
      have hu3_col : ∀ t < d0 - 1, (if (1 : ℕ) = 0 then c2 + d0 - 1 + t else c2 + d0 - 1 - t) < q := fun t ht => by simp; wr_omega
      have hu3_sub : (1 : ℕ) = 1 → ∀ t < d0 - 1, t ≤ c2 + d0 - 1 := fun _ t ht => by wr_omega
      have hu3_fit : (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length + (u3.flatMap cellF).length ≤ outBase.length := by
        simp only [List.length_append]; wr_omega
      sep_step -- seq_assoc
      sep_step from (M, q, tr, a, c2 + 1, d0, 0, outBase, pref)
      have hpos_eq : pos = (pref ++ u1.flatMap cellF).length := by rw [List.length_append]; assumption
      have hout1 : (pref ++ u1.flatMap cellF) ++ outBase.drop (pref.length + (u1.flatMap cellF).length) =
          (pref ++ u1.flatMap cellF) ++ outBase.drop (pref ++ u1.flatMap cellF).length := by simp
      sep_apply (congrArg (Assn.list outAddr) hout1)
      sep_step -- seq_assoc
      sep_step from (M, q, tr, a + 1, c2 + d0, b - a, outBase, pref ++ u1.flatMap cellF)
      have hpos1_eq : pos_1 = (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length := by
        rw [List.length_append]; assumption
      have hout2 : ((pref ++ u1.flatMap cellF) ++ u2.flatMap cellF) ++
          outBase.drop ((pref ++ u1.flatMap cellF).length + (u2.flatMap cellF).length) =
          (pref ++ u1.flatMap cellF ++ u2.flatMap cellF) ++
          outBase.drop (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length := by
        simp only [List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hout2)
      sep_step from (M, q, tr, b, c2 + d0 - 1, d0 - 1, 1, outBase, pref ++ u1.flatMap cellF ++ u2.flatMap cellF)
      have hfin_out : ((pref ++ u1.flatMap cellF ++ u2.flatMap cellF) ++ u3.flatMap cellF) ++
          outBase.drop ((pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length + (u3.flatMap cellF).length) =
          (pref ++ (agUTurnCoords p c1 c2 R i j).flatMap cellF) ++
          outBase.drop (pref.length + ((agUTurnCoords p c1 c2 R i j).flatMap cellF).length) := by
        rw [hut_flat]; simp only [List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hfin_out)
      sep_step -- return pos
      · unfold agEmitUTurnCost agEmitHorizSegCost agEmitVertSegCost
        rw [hut_eq]; simp [u1, u2, u3, agHorizSegCoords, agVertSegCoords]; wr_omega
      · rw [hpos_2, hut_flat]; simp only [List.length_append, u1, u2, u3, cellF]; wr_omega
    · have hnev : ¬ i % 2 = 0 := by wr_omega
      wr_set u1 := agHorizSegCoords a (c1 - 1) d0 1
      wr_set u2 := agVertSegCoords (a + 1) (c1 - d0) (b - a)
      wr_set u3 := agHorizSegCoords b (c1 - d0 + 1) (d0 - 1) 0
      have hut_eq : agUTurnCoords p c1 c2 R i j = u1 ++ u2 ++ u3 := by
        simp [agUTurnCoords, hi1, hnev, u1, u2, u3, kPos, sl, a, b, d0]
      have hut_flat : (agUTurnCoords p c1 c2 R i j).flatMap cellF =
          u1.flatMap cellF ++ u2.flatMap cellF ++ u3.flatMap cellF := by rw [hut_eq]; simp
      have hfit3 : pref.length + (u1.flatMap cellF).length + (u2.flatMap cellF).length + (u3.flatMap cellF).length ≤
          outBase.length := by rw [hut_flat] at hfit; simp only [List.length_append] at hfit; wr_omega
      have hu1_col : ∀ t < d0, (if (1 : ℕ) = 0 then c1 - 1 + t else c1 - 1 - t) < q := fun t ht => by simp; wr_omega
      have hu1_sub : (1 : ℕ) = 1 → ∀ t < d0, t ≤ c1 - 1 := fun _ t ht => by wr_omega
      have hu1_fit : pref.length + (u1.flatMap cellF).length ≤ outBase.length := by wr_omega
      have hu2_row : ∀ t < b - a, a + 1 + t < q := fun t ht => by wr_omega
      have hu2_fit : (pref ++ u1.flatMap cellF).length + (u2.flatMap cellF).length ≤ outBase.length := by
        rw [List.length_append]; wr_omega
      have hu3_col : ∀ t < d0 - 1, (if (0 : ℕ) = 0 then c1 - d0 + 1 + t else c1 - d0 + 1 - t) < q := fun t ht => by simp; wr_omega
      have hu3_fit : (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length + (u3.flatMap cellF).length ≤ outBase.length := by
        simp only [List.length_append]; wr_omega
      sep_step -- seq_assoc
      sep_step from (M, q, tr, a, c1 - 1, d0, 1, outBase, pref)
      have hpos_eq : pos = (pref ++ u1.flatMap cellF).length := by rw [List.length_append]; assumption
      have hout1 : (pref ++ u1.flatMap cellF) ++ outBase.drop (pref.length + (u1.flatMap cellF).length) =
          (pref ++ u1.flatMap cellF) ++ outBase.drop (pref ++ u1.flatMap cellF).length := by simp
      sep_apply (congrArg (Assn.list outAddr) hout1)
      sep_step -- seq_assoc
      sep_step from (M, q, tr, a + 1, c1 - d0, b - a, outBase, pref ++ u1.flatMap cellF)
      have hpos1_eq : pos_1 = (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length := by
        rw [List.length_append]; assumption
      have hout2 : ((pref ++ u1.flatMap cellF) ++ u2.flatMap cellF) ++
          outBase.drop ((pref ++ u1.flatMap cellF).length + (u2.flatMap cellF).length) =
          (pref ++ u1.flatMap cellF ++ u2.flatMap cellF) ++
          outBase.drop (pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length := by
        simp only [List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hout2)
      sep_step from (M, q, tr, b, c1 - d0 + 1, d0 - 1, 0, outBase, pref ++ u1.flatMap cellF ++ u2.flatMap cellF)
      have hfin_out : ((pref ++ u1.flatMap cellF ++ u2.flatMap cellF) ++ u3.flatMap cellF) ++
          outBase.drop ((pref ++ u1.flatMap cellF ++ u2.flatMap cellF).length + (u3.flatMap cellF).length) =
          (pref ++ (agUTurnCoords p c1 c2 R i j).flatMap cellF) ++
          outBase.drop (pref.length + ((agUTurnCoords p c1 c2 R i j).flatMap cellF).length) := by
        rw [hut_flat]; simp only [List.append_assoc, List.length_append, Nat.add_assoc]
      sep_apply (congrArg (Assn.list outAddr) hfin_out)
      sep_step -- return pos
      · unfold agEmitUTurnCost agEmitHorizSegCost agEmitVertSegCost
        rw [hut_eq]; simp [u1, u2, u3, agHorizSegCoords, agVertSegCoords]; wr_omega
      · rw [hpos_2, hut_flat]; simp only [List.length_append, u1, u2, u3, cellF]; wr_omega
  · have hi1 : ¬ i + 1 < p := by wr_omega
    have hut_nil : agUTurnCoords p c1 c2 R i j = [] := by simp [agUTurnCoords, hi1]
    sep_step -- skip
    have hfin_out : pref ++ outBase.drop pref.length =
        (pref ++ (agUTurnCoords p c1 c2 R i j).flatMap cellF) ++
        outBase.drop (pref.length + ((agUTurnCoords p c1 c2 R i j).flatMap cellF).length) := by
      simp [hut_nil]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    unfold agEmitUTurnCost; wr_omega


end

end MinorDecomp
