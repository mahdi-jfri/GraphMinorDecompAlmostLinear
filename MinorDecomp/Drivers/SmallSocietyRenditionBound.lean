module

public import MinorDecomp.Drivers.SmallSocietySearchTime
import MinorDecomp.Drivers.SmallSocietyMapShrink
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import MinorDecomp.Wram.FastArithHook

/-!
# Encoding size bound for cylindrical renditions

Any valid cylindrical rendition `R` of a valid society `S` of size `N = |V(G)| + |E(G)|`
and depth at most `d` can be reduced to another valid cylindrical rendition `R'` of `S`
of depth at most `d` whose tagged encoding `1 :: R'.encode` has length at most
`200 * (N + 2)` and every word at most `200 * (N + 2)`.

The reduction retains only the center cell, the cells owning an edge, and the cells
containing a non-node vertex (at most `N + 1` cells), deduplicates each cell's vertex and
edge lists, and shrinks the underlying sphere `NodeMap` by `NodeMap.exists_shrunk_sphere`
to at most `4 * (n + (k + 1) + 1) ≤ 8 * N + 12` flags.
-/

public section

namespace MinorDecomp

private theorem sum_disjoint_finset_card_le {k B : ℕ} (S : Fin k → Finset ℕ)
    (hsub : ∀ i : Fin k, ∀ x ∈ S i, x < B)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S i) (S j)) :
    (∑ i : Fin k, (S i).card) ≤ B := by
  rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)]
  have hsub' : Finset.univ.biUnion S ⊆ Finset.range B := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_range.mpr (hsub i x hxi)
  exact (Finset.card_le_card hsub').trans (by simp)

private theorem list_sum_ofFn {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem nodeMap_encode_length (M : NodeMap) :
    M.encode.length = 1 + 4 * M.F := by
  simp only [NodeMap.encode, Map.encode, List.length_append, List.length_cons, List.length_ofFn]
  wr_omega

private theorem rendCell_encode_length (c : Cell) :
    c.encode.length = 4 + c.ports.length + c.verts.length + c.edges.length := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

private theorem rendition_encode_length (R : Rendition) :
    (1 :: R.encode).length =
      5 + 4 * R.map.F + (R.cells.map (fun c => c.encode.length)).sum := by
  simp only [Rendition.encode, List.length_cons, List.length_append, List.length_nil,
    nodeMap_encode_length, List.length_flatMap]
  wr_omega

private theorem nodeMap_encode_words_le {M : NodeMap} {n : ℕ}
    (hbound : ∀ v, M.IsNode v → v < n) {w : ℕ} (hw : w ∈ M.encode) :
    w ≤ max M.F n := by
  simp only [NodeMap.encode, Map.encode, List.mem_append, List.mem_cons, List.mem_ofFn] at hw
  rcases hw with (((rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
  · exact le_max_left _ _
  · exact le_trans (le_of_lt (M.t0 x).isLt) (le_max_left _ _)
  · exact le_trans (le_of_lt (M.t1 x).isLt) (le_max_left _ _)
  · exact le_trans (le_of_lt (M.t2 x).isLt) (le_max_left _ _)
  · cases h : M.lab x with
    | none => simp [labCode]
    | some v =>
      simp only [labCode]
      have hv : v < n := hbound v ⟨x, h⟩
      exact le_trans (by wr_omega : v + 1 ≤ n) (le_max_right _ _)

private theorem cell_encode_words_le {c : Cell} {n m F : ℕ}
    (hp : c.ports.length ≤ n) (hpm : ∀ v ∈ c.ports, v < n)
    (hv : c.verts.length ≤ n) (hvm : ∀ v ∈ c.verts, v < n)
    (he : c.edges.length ≤ m) (hem : ∀ j ∈ c.edges, j < m)
    (hf : c.face < F) {w : ℕ} (hw : w ∈ c.encode) :
    w ≤ max F (max n m) := by
  simp only [Cell.encode, encList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((rfl | h) | (rfl | h)) | (rfl | h)) | rfl
  · exact le_trans hp (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_of_lt (hpm w h)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans hv (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_of_lt (hvm w h)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans he (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_of_lt (hem w h)) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_of_lt hf) (le_max_left _ _)

private def natDedup (xs : List ℕ) : List ℕ := xs.dedup

private theorem mem_natDedup {xs : List ℕ} {x : ℕ} : x ∈ natDedup xs ↔ x ∈ xs :=
  List.mem_dedup

private theorem nodup_natDedup (xs : List ℕ) : (natDedup xs).Nodup :=
  List.nodup_dedup xs

/-- Any valid cylindrical rendition of a valid society `S` of depth at most `d` can be replaced
by one whose tagged encoding has length and every word bounded by `smallSocietyWordBound S.size`. -/
theorem exists_bounded_rendition {S : Society} {R : Rendition} {d : ℕ}
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (hDepth : R.DepthAtMost S d) :
    ∃ R' : Rendition,
      R'.IsRendition S ∧ R'.IsCylindrical ∧ R'.DepthAtMost S d ∧
      (1 :: R'.encode).length ≤ smallSocietyWordBound S.size ∧
      ∀ w ∈ 1 :: R'.encode, w ≤ smallSocietyWordBound S.size := by
  classical
  let n := S.graph.n
  let m := S.graph.m
  let N := S.size
  have hN : N = n + m := rfl
  obtain ⟨hM_val, hM_χ, hM_bound, ⟨hOuter_lt, hOuter_app⟩, hCells_ok, hFace_outer, hFace_dist,
    hEdge_ends, hEdge_uniq, hVert_cov, hNode_port, hShared_node⟩ := hR
  -- Step 1: Retain center, edge-owning cells, and non-node-containing cells.
  let keep : Fin R.cells.length → Prop := fun i =>
    i.1 = R.center ∨ R.cells[i].edges ≠ [] ∨ ∃ v ∈ R.cells[i].verts, ¬ R.map.IsNode v
  let keptIdx : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter (fun i => decide (keep i))
  have hkept_nodup : keptIdx.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
  have hkept_mem : ∀ i : Fin R.cells.length, i ∈ keptIdx ↔ keep i := by
    intro i; simp [keptIdx]
  let ctrIdx : Fin R.cells.length := ⟨R.center, hCyl.1⟩
  have hctr_mem : ctrIdx ∈ keptIdx := (hkept_mem ctrIdx).mpr (Or.inl rfl)
  -- Bound `keptIdx.length ≤ N + 1`.
  let k := keptIdx.length
  have hk_le : k ≤ N + 1 := by
    let hasNN : Fin R.cells.length → Prop := fun i => ∃ v ∈ R.cells[i].verts, ¬ R.map.IsNode v
    let A : Finset (Fin R.cells.length) := {ctrIdx}
    let B : Finset (Fin R.cells.length) := Finset.univ.filter fun i => R.cells[i].edges ≠ []
    let C : Finset (Fin R.cells.length) := Finset.univ.filter hasNN
    have hsub : keptIdx.toFinset ⊆ A ∪ B ∪ C := by
      intro i hi
      have hki := (hkept_mem i).mp (List.mem_toFinset.mp hi)
      simp only [Finset.mem_union, A, B, C, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, hasNN]
      rcases hki with hc | he | hv
      · exact Or.inl (Or.inl (Fin.ext hc))
      · exact Or.inl (Or.inr he)
      · exact Or.inr hv
    have hA : A.card ≤ 1 := by simp [A]
    have hB : B.card ≤ m := by
      let fB : B → Fin m := fun ⟨i, hi⟩ =>
        have hne : R.cells[i].edges ≠ [] := (Finset.mem_filter.mp hi).2
        have hmem : R.cells[i].edges.head hne ∈ R.cells[i].edges := List.head_mem hne
        ⟨R.cells[i].edges.head hne,
          (hEdge_ends R.cells[i] (List.getElem_mem i.isLt) _ hmem).1⟩
      have hfB_inj : Function.Injective fB := by
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        apply Subtype.ext
        have hne₁ : R.cells[i₁].edges ≠ [] := (Finset.mem_filter.mp hi₁).2
        have hne₂ : R.cells[i₂].edges ≠ [] := (Finset.mem_filter.mp hi₂).2
        let j := R.cells[i₁].edges.head hne₁
        have hj₁ : j ∈ R.cells[i₁].edges := List.head_mem hne₁
        have hj₂ : j ∈ R.cells[i₂].edges := by
          have : j = R.cells[i₂].edges.head hne₂ := congrArg Fin.val heq
          rw [this]; exact List.head_mem hne₂
        have hjm : j < m := (hEdge_ends R.cells[i₁] (List.getElem_mem i₁.isLt) j hj₁).1
        obtain ⟨i₀, _, huniq⟩ := hEdge_uniq j hjm
        exact (huniq i₁ hj₁).trans (huniq i₂ hj₂).symm
      have hcard := Nat.card_le_card_of_injective fB hfB_inj
      simpa [Nat.card_eq_fintype_card] using hcard
    have hC : C.card ≤ n := by
      have hC_mem : ∀ i ∈ C, hasNN i := fun i hi => (Finset.mem_filter.mp hi).2
      let fC : C → Fin n := fun ⟨i, hi⟩ =>
        have hex : ∃ v ∈ R.cells[i].verts, ¬ R.map.IsNode v := hC_mem i hi
        ⟨hex.choose, (hCells_ok R.cells[i] (List.getElem_mem i.isLt)).2.2.1 _ hex.choose_spec.1⟩
      have hfC_inj : Function.Injective fC := by
        rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        apply Subtype.ext
        by_contra hne
        have hex₁ : ∃ v ∈ R.cells[i₁].verts, ¬ R.map.IsNode v := hC_mem i₁ hi₁
        have hex₂ : ∃ v ∈ R.cells[i₂].verts, ¬ R.map.IsNode v := hC_mem i₂ hi₂
        have hveq : hex₁.choose = hex₂.choose := congrArg Fin.val heq
        have hv1 : hex₁.choose ∈ R.cells[i₁].verts := hex₁.choose_spec.1
        have hv2 : hex₁.choose ∈ R.cells[i₂].verts := hveq ▸ hex₂.choose_spec.1
        exact hex₁.choose_spec.2 (hShared_node i₁ i₂ hne _ hv1 hv2)
      have hcard := Nat.card_le_card_of_injective fC hfC_inj
      simpa [Nat.card_eq_fintype_card] using hcard
    have htot := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    rw [List.toFinset_card_of_nodup hkept_nodup] at htot
    dsimp only [k]; wr_omega
  -- Step 2: Shrink the sphere `NodeMap` with `k + 1` marked faces (outer + `k` retained cells).
  let faces : Fin (k + 1) → Fin R.map.F := fun j =>
    if h : j.1 = 0 then ⟨R.outer, hOuter_lt⟩
    else
      let idx := keptIdx[j.1 - 1]'(by have := j.isLt; dsimp only [k]; wr_omega)
      ⟨R.cells[idx].face, (hCells_ok R.cells[idx] (List.getElem_mem idx.isLt)).2.2.2.1⟩
  let ω : Fin (k + 1) → List ℕ := fun j =>
    if h : j.1 = 0 then S.sites
    else
      let idx := keptIdx[j.1 - 1]'(by have := j.isLt; dsimp only [k]; wr_omega)
      R.cells[idx].ports
  have hfaces_dist : ∀ i j : Fin (k + 1), i ≠ j → ¬ R.map.SameFace (faces i) (faces j) := by
    intro i j hij
    dsimp only [faces]
    split_ifs with hi hj hj
    · exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
    · have := hFace_outer R.cells[keptIdx[j.1 - 1]] (List.getElem_mem _)
        (hCells_ok _ (List.getElem_mem _)).2.2.2.1 hOuter_lt
      exact fun h => this h.symm
    · exact hFace_outer R.cells[keptIdx[i.1 - 1]] (List.getElem_mem _)
        (hCells_ok _ (List.getElem_mem _)).2.2.2.1 hOuter_lt
    · have hne_idx : keptIdx[i.1 - 1]'(by have := i.isLt; dsimp only [k]; wr_omega) ≠
          keptIdx[j.1 - 1]'(by have := j.isLt; dsimp only [k]; wr_omega) := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hkept_nodup).mp heq
        exact hij (Fin.ext (by wr_omega))
      exact hFace_dist _ _ hne_idx _ _
  have hω_nd : ∀ i : Fin (k + 1), (ω i).Nodup := by
    intro i; dsimp only [ω]
    split_ifs with hi
    · exact hS.2.1
    · exact (hCells_ok _ (List.getElem_mem _)).1
  have hω_app : ∀ i : Fin (k + 1), R.map.AppearsAround (faces i) (ω i) := by
    intro i; dsimp only [faces, ω]
    split_ifs with hi
    · exact hOuter_app
    · exact (hCells_ok _ (List.getElem_mem _)).2.2.2.2
  obtain ⟨M', faces', hM'_val, hM'_χ, hM'_node, hM'_F, hfaces'_dist, hfaces'_app⟩ :=
    NodeMap.exists_shrunk_sphere hM_val hM_χ hM_bound faces ω hfaces_dist hω_nd hω_app
  -- Step 3: Build the reduced rendition `R'`.
  let mkCell : Fin k → Cell := fun i =>
    let idx := keptIdx[i.1]'i.isLt
    let c := R.cells[idx.1]'idx.isLt
    { ports := c.ports
      verts := natDedup c.verts
      edges := natDedup c.edges
      face := (faces' ⟨i.1 + 1, by wr_omega⟩).1 }
  let cells' : List Cell := List.ofFn mkCell
  have hcells'_len : cells'.length = k := List.length_ofFn
  obtain ⟨center', hcenter'_lt, hkept_center⟩ := List.mem_iff_getElem.mp hctr_mem
  let R' : Rendition :=
    { map := M'
      outer := (faces' ⟨0, by wr_omega⟩).1
      cells := cells'
      center := center' }
  have hR'_cell : ∀ i : Fin R'.cells.length,
      R'.cells[i] = mkCell ⟨i.1, by have := i.isLt; simpa [R', cells'] using this⟩ := by
    intro i
    change (List.ofFn mkCell)[i.1]'(by simpa [R', cells'] using i.isLt) = _
    simp [List.getElem_ofFn]
  have hR'_mem_cell : ∀ c' ∈ R'.cells, ∃ i : Fin k, c' = mkCell i := by
    intro c' hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
    exact ⟨⟨i, by simpa [R', cells'] using hi⟩, hR'_cell ⟨i, hi⟩⟩
  -- Step 4: Verify `R'.IsRendition S`, `R'.IsCylindrical`, `R'.DepthAtMost S d`.
  have hR'_rend : R'.IsRendition S := by
    refine ⟨hM'_val, hM'_χ, fun v hv => hM_bound v ((hM'_node v).mp hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨(faces' ⟨0, by wr_omega⟩).isLt, ?_⟩
      simpa [R', ω] using hfaces'_app ⟨0, by wr_omega⟩
    · intro c' hc'
      obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
      let idx := keptIdx[i.1]'i.isLt
      have hci := hCells_ok (R.cells[idx.1]'idx.isLt) (List.getElem_mem _)
      refine ⟨hci.1, fun v hv => mem_natDedup.mpr (hci.2.1 v hv),
        fun v hv => hci.2.2.1 v (mem_natDedup.mp hv),
        (faces' ⟨i.1 + 1, by wr_omega⟩).isLt, ?_⟩
      have happ := hfaces'_app ⟨i.1 + 1, by wr_omega⟩
      simpa [mkCell, ω] using happ
    · intro c' hc' hc_lt ho_lt
      obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
      have hne : (⟨i.1 + 1, by wr_omega⟩ : Fin (k + 1)) ≠ ⟨0, by wr_omega⟩ := by
        intro h; have h' := congrArg Fin.val h; dsimp at h'; wr_omega
      exact hfaces'_dist ⟨i.1 + 1, by wr_omega⟩ ⟨0, by wr_omega⟩ hne
    · intro i j hij hi_lt hj_lt
      have hi : i.1 < k := by simpa [R', cells'] using i.isLt
      have hj : j.1 < k := by simpa [R', cells'] using j.isLt
      have hne : (⟨i.1 + 1, by wr_omega⟩ : Fin (k + 1)) ≠ ⟨j.1 + 1, by wr_omega⟩ := by
        intro h; exact hij (Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; wr_omega))
      have hfi : (⟨R'.cells[i].face, hi_lt⟩ : Fin M'.F) = faces' ⟨i.1 + 1, by wr_omega⟩ := by
        apply Fin.ext; dsimp only; rw [hR'_cell i]
      have hfj : (⟨R'.cells[j].face, hj_lt⟩ : Fin M'.F) = faces' ⟨j.1 + 1, by wr_omega⟩ := by
        apply Fin.ext; dsimp only; rw [hR'_cell j]
      rw [hfi, hfj]
      exact hfaces'_dist _ _ hne
    · intro c' hc' j hj
      obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
      let idx := keptIdx[i.1]'i.isLt
      have hj' : j ∈ (R.cells[idx.1]'idx.isLt).edges := mem_natDedup.mp hj
      obtain ⟨hjm, h1, h2⟩ := hEdge_ends _ (List.getElem_mem _) j hj'
      exact ⟨hjm, mem_natDedup.mpr h1, mem_natDedup.mpr h2⟩
    · intro j hjm
      obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := hEdge_uniq j hjm
      have hi₀_keep : i₀ ∈ keptIdx :=
        (hkept_mem i₀).mpr (Or.inr (Or.inl (List.ne_nil_of_mem hi₀_mem)))
      obtain ⟨pos, hpos_lt, hget⟩ := List.mem_iff_getElem.mp hi₀_keep
      let idx' : Fin R'.cells.length := ⟨pos, by rw [show R'.cells.length = k from hcells'_len]; exact hpos_lt⟩
      refine ⟨idx', ?_, fun i' hi' => ?_⟩
      · rw [hR'_cell idx']
        change j ∈ natDedup (R.cells[(keptIdx[pos]'hpos_lt).1]'(keptIdx[pos]'hpos_lt).isLt).edges
        rw [hget]; exact mem_natDedup.mpr hi₀_mem
      · rw [hR'_cell i'] at hi'
        have hi'_lt : i'.1 < k := by simpa [R', cells'] using i'.isLt
        have hmem' : j ∈ (R.cells[(keptIdx[i'.1]'hi'_lt).1]'(keptIdx[i'.1]'hi'_lt).isLt).edges :=
          mem_natDedup.mp hi'
        have heq_orig : keptIdx[i'.1]'hi'_lt = i₀ := hi₀_uniq _ hmem'
        have heq_pos : i'.1 = pos :=
          (List.Nodup.getElem_inj_iff hkept_nodup).mp (heq_orig.trans hget.symm)
        exact Fin.ext heq_pos
    · intro v hvn
      by_cases hnode : R.map.IsNode v
      · exact Or.inl ((hM'_node v).mpr hnode)
      · rcases hVert_cov v hvn with hn' | ⟨c, hc, hv⟩
        · exact False.elim (hnode hn')
        · obtain ⟨i₀, hi₀_lt, rfl⟩ := List.mem_iff_getElem.mp hc
          have hi₀_keep : (⟨i₀, hi₀_lt⟩ : Fin R.cells.length) ∈ keptIdx :=
            (hkept_mem ⟨i₀, hi₀_lt⟩).mpr (Or.inr (Or.inr ⟨v, hv, hnode⟩))
          obtain ⟨pos, hpos_lt, hget⟩ := List.mem_iff_getElem.mp hi₀_keep
          refine Or.inr ⟨mkCell ⟨pos, hpos_lt⟩, List.mem_ofFn.mpr ⟨⟨pos, hpos_lt⟩, rfl⟩, ?_⟩
          change v ∈ natDedup (R.cells[(keptIdx[pos]'hpos_lt).1]'(keptIdx[pos]'hpos_lt).isLt).verts
          rw [hget]; exact mem_natDedup.mpr hv
    · intro c' hc' v hv hnode'
      obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
      exact hNode_port _ (List.getElem_mem _) v (mem_natDedup.mp hv) ((hM'_node v).mp hnode')
    · intro i j hij v hvi hvj
      rw [hR'_cell i] at hvi; rw [hR'_cell j] at hvj
      have hi : i.1 < k := by simpa [R', cells'] using i.isLt
      have hj : j.1 < k := by simpa [R', cells'] using j.isLt
      have hne : keptIdx[i.1]'hi ≠ keptIdx[j.1]'hj := by
        intro heq; exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hkept_nodup).mp heq))
      exact (hM'_node v).mpr (hShared_node _ _ hne v (mem_natDedup.mp hvi) (mem_natDedup.mp hvj))
  have hR'_cyl : R'.IsCylindrical := by
    refine ⟨by simpa [R', cells'] using hcenter'_lt, fun i hi_ne => ?_⟩
    rw [hR'_cell i]
    have hi : i.1 < k := by simpa [R', cells'] using i.isLt
    have hne : (keptIdx[i.1]'hi).1 ≠ R.center := by
      intro heq
      have hfin : keptIdx[i.1]'hi = ctrIdx := Fin.ext heq
      have hpos := (List.Nodup.getElem_inj_iff hkept_nodup).mp (hfin.trans hkept_center.symm)
      exact hi_ne hpos
    exact hCyl.2 (keptIdx[i.1]'hi) hne
  have hR'_depth : R'.DepthAtMost S d := by
    intro c' hc' hports T hT
    obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
    let idx := keptIdx[i.1]'i.isLt
    have hV : {v | v ∈ (mkCell i).verts} = {v | v ∈ (R.cells[idx.1]'idx.isLt).verts} :=
      Set.ext fun v => mem_natDedup
    have hE : {j | j ∈ (mkCell i).edges} = {j | j ∈ (R.cells[idx.1]'idx.isLt).edges} :=
      Set.ext fun j => mem_natDedup
    rw [hV, hE] at hT
    exact hDepth (R.cells[idx.1]'idx.isLt) (List.getElem_mem _) hports T hT
  -- Step 5: Encoding length and word bounds.
  have hMF'_le : M'.F ≤ 8 * N + 12 := by
    have : M'.F ≤ 4 * (n + (k + 1) + 1) := hM'_F
    wr_omega
  -- Per-cell terminal, vertex, edge bounds.
  have hports_le_n : ∀ i : Fin k, (mkCell i).ports.length ≤ n := by
    intro i
    let idx := keptIdx[i.1]'i.isLt
    have hci := hCells_ok (R.cells[idx.1]'idx.isLt) (List.getElem_mem _)
    have hsub : (mkCell i).ports.toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.mpr (hci.2.2.1 v (hci.2.1 v (List.mem_toFinset.mp hv)))
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hci.1, Finset.card_range] at this
  have hverts_le_n : ∀ i : Fin k, (mkCell i).verts.length ≤ n := by
    intro i
    let idx := keptIdx[i.1]'i.isLt
    have hci := hCells_ok (R.cells[idx.1]'idx.isLt) (List.getElem_mem _)
    have hsub : (mkCell i).verts.toFinset ⊆ Finset.range n := fun v hv =>
      Finset.mem_range.mpr (hci.2.2.1 v (mem_natDedup.mp (List.mem_toFinset.mp hv)))
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (nodup_natDedup _), Finset.card_range] at this
  have hedges_le_m : ∀ i : Fin k, (mkCell i).edges.length ≤ m := by
    intro i
    have hsub : (mkCell i).edges.toFinset ⊆ Finset.range m := fun j hj =>
      Finset.mem_range.mpr (hEdge_ends _ (List.getElem_mem _) j (mem_natDedup.mp (List.mem_toFinset.mp hj))).1
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (nodup_natDedup _), Finset.card_range] at this
  have hsum_ports : (∑ i : Fin k, (mkCell i).ports.length) ≤ n + 3 * k := by
    have hle : ∀ i : Fin k, (mkCell i).ports.length ≤ (if i.1 = center' then n else 3) := by
      intro i
      split_ifs with hc
      · exact hports_le_n i
      · have hne : (keptIdx[i.1]'i.isLt).1 ≠ R.center := by
          intro heq
          have hfin : keptIdx[i.1]'i.isLt = ctrIdx := Fin.ext heq
          exact hc ((List.Nodup.getElem_inj_iff hkept_nodup).mp (hfin.trans hkept_center.symm))
        exact hCyl.2 (keptIdx[i.1]'i.isLt) hne
    calc ∑ i : Fin k, (mkCell i).ports.length
        ≤ ∑ i : Fin k, (if i.1 = center' then n else 3) := Finset.sum_le_sum fun i _ => hle i
      _ ≤ ∑ i : Fin k, ((if i = ⟨center', hcenter'_lt⟩ then n else 0) + 3) := by
          apply Finset.sum_le_sum; intro i _
          by_cases h : i.1 = center'
          · have hfin : i = ⟨center', hcenter'_lt⟩ := Fin.ext h
            simp [hfin]
          · have hfin : i ≠ ⟨center', hcenter'_lt⟩ := fun heq => h (congrArg Fin.val heq)
            simp [h, hfin]
      _ = n + 3 * k := by
          have h1 : (∑ x : Fin k, if x = ⟨center', hcenter'_lt⟩ then n else 0) = n := by
            simp
          have h2 : (∑ _ : Fin k, (3 : ℕ)) = 3 * k := by
            simp [mul_comm]
          rw [Finset.sum_add_distrib, h1, h2]
  have hsum_verts : (∑ i : Fin k, (mkCell i).verts.length) ≤ (∑ i : Fin k, (mkCell i).ports.length) + n := by
    let nonNodes : Fin k → Finset ℕ := fun i =>
      (mkCell i).verts.toFinset.filter fun v => ¬ R.map.IsNode v
    have hcell_split : ∀ i : Fin k, (mkCell i).verts.length ≤ (mkCell i).ports.length + (nonNodes i).card := by
      intro i
      have hsub : (mkCell i).verts.toFinset ⊆ (mkCell i).ports.toFinset ∪ nonNodes i := by
        intro v hv
        simp only [Finset.mem_union, nonNodes, Finset.mem_filter, List.mem_toFinset] at hv ⊢
        by_cases hnode : R.map.IsNode v
        · exact Or.inl (hNode_port _ (List.getElem_mem _) v (mem_natDedup.mp hv) hnode)
        · exact Or.inr ⟨hv, hnode⟩
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [List.toFinset_card_of_nodup (nodup_natDedup _),
        List.toFinset_card_of_nodup (hCells_ok _ (List.getElem_mem _)).1] at hcard
      exact hcard
    have hnn_sum : (∑ i : Fin k, (nonNodes i).card) ≤ n := by
      apply sum_disjoint_finset_card_le nonNodes
      · intro i v hv
        have hvm := (Finset.mem_filter.mp hv).1
        exact (hCells_ok _ (List.getElem_mem _)).2.2.1 v (mem_natDedup.mp (List.mem_toFinset.mp hvm))
      · intro i j hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        have h1 := Finset.mem_filter.mp hvi
        have h2 := Finset.mem_filter.mp hvj
        have hne : keptIdx[i.1]'i.isLt ≠ keptIdx[j.1]'j.isLt := fun heq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hkept_nodup).mp heq))
        exact h1.2 (hShared_node _ _ hne v (mem_natDedup.mp (List.mem_toFinset.mp h1.1))
          (mem_natDedup.mp (List.mem_toFinset.mp h2.1)))
    calc ∑ i : Fin k, (mkCell i).verts.length
        ≤ ∑ i : Fin k, ((mkCell i).ports.length + (nonNodes i).card) :=
          Finset.sum_le_sum fun i _ => hcell_split i
      _ = (∑ i : Fin k, (mkCell i).ports.length) + ∑ i : Fin k, (nonNodes i).card :=
          Finset.sum_add_distrib
      _ ≤ _ := Nat.add_le_add_left hnn_sum _
  have hsum_edges : (∑ i : Fin k, (mkCell i).edges.length) ≤ m := by
    have hcard : ∀ i : Fin k, (mkCell i).edges.length = (mkCell i).edges.toFinset.card := fun i =>
      (List.toFinset_card_of_nodup (nodup_natDedup _)).symm
    simp_rw [hcard]
    apply sum_disjoint_finset_card_le (fun i => (mkCell i).edges.toFinset)
    · intro i j hj
      exact (hEdge_ends _ (List.getElem_mem _) j (mem_natDedup.mp (List.mem_toFinset.mp hj))).1
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have h1 : e ∈ (R.cells[(keptIdx[i.1]'i.isLt).1]'(keptIdx[i.1]'i.isLt).isLt).edges :=
        mem_natDedup.mp (List.mem_toFinset.mp hei)
      have h2 : e ∈ (R.cells[(keptIdx[j.1]'j.isLt).1]'(keptIdx[j.1]'j.isLt).isLt).edges :=
        mem_natDedup.mp (List.mem_toFinset.mp hej)
      obtain ⟨i₀, _, huniq⟩ := hEdge_uniq e (hEdge_ends _ (List.getElem_mem _) e h1).1
      have heq : keptIdx[i.1]'i.isLt = keptIdx[j.1]'j.isLt := (huniq _ h1).trans (huniq _ h2).symm
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hkept_nodup).mp heq))
  have hcells_words : (R'.cells.map (fun c => c.encode.length)).sum ≤ 14 * N + 10 := by
    have hmap : R'.cells.map (fun c => c.encode.length) =
        List.ofFn (fun i : Fin k => (mkCell i).encode.length) := by
      rw [show R'.cells = List.ofFn mkCell from rfl, List.map_ofFn]; rfl
    rw [hmap, list_sum_ofFn]
    have hsum_eq : (∑ i : Fin k, (mkCell i).encode.length) =
        4 * k + (∑ i : Fin k, (mkCell i).ports.length) +
        (∑ i : Fin k, (mkCell i).verts.length) +
        (∑ i : Fin k, (mkCell i).edges.length) := by
      simp_rw [rendCell_encode_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm k 4]
    wr_omega
  have hlen_bound : (1 :: R'.encode).length ≤ smallSocietyWordBound S.size := by
    rw [rendition_encode_length]
    dsimp only [R'] at hcells_words ⊢
    unfold smallSocietyWordBound
    wr_omega
  have hwords_bound : ∀ w ∈ 1 :: R'.encode, w ≤ smallSocietyWordBound S.size := by
    intro w hw
    simp only [Rendition.encode, List.mem_cons, List.mem_append, List.mem_flatMap,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | (hmap | rfl | rfl | ⟨c', hc', hcw⟩) | rfl
    · unfold smallSocietyWordBound; wr_omega
    · have := nodeMap_encode_words_le (fun v hv => hM_bound v ((hM'_node v).mp hv)) hmap
      unfold smallSocietyWordBound; wr_omega
    · have := (faces' ⟨0, by wr_omega⟩).isLt
      dsimp only [R']; unfold smallSocietyWordBound; wr_omega
    · dsimp only [R']; rw [hcells'_len]; unfold smallSocietyWordBound; wr_omega
    · obtain ⟨i, rfl⟩ := hR'_mem_cell c' hc'
      let idx := keptIdx[i.1]'i.isLt
      have hci := hCells_ok (R.cells[idx.1]'idx.isLt) (List.getElem_mem _)
      have hcw' := cell_encode_words_le (hports_le_n i) (fun v hv => hci.2.2.1 v (hci.2.1 v hv))
        (hverts_le_n i) (fun v hv => hci.2.2.1 v (mem_natDedup.mp hv))
        (hedges_le_m i) (fun j hj => (hEdge_ends _ (List.getElem_mem _) j (mem_natDedup.mp hj)).1)
        (faces' ⟨i.1 + 1, by wr_omega⟩).isLt hcw
      unfold smallSocietyWordBound; wr_omega
    · unfold smallSocietyWordBound; wr_omega
  exact ⟨R', hR'_rend, hR'_cyl, hR'_depth, hlen_bound, hwords_bound⟩

/-- Any valid answer to Theorem 2.2 can be replaced by one whose encoding length and every word
are bounded by `smallSocietyWordBound S.size` (`200 * (S.size + 2)`). -/
theorem exists_bounded_societyAnswer {q : ℕ} {S : Society} {out : List ℕ}
    (hS : S.IsValid) (hans : IsSocietyAnswer q S out) :
    ∃ out' : List ℕ, IsSocietyAnswer q S out' ∧
      out'.length ≤ smallSocietyWordBound S.size ∧
      ∀ w ∈ out', w ≤ smallSocietyWordBound S.size := by
  rcases hans with ⟨T, hT, hCrook, hLen, rfl⟩ | ⟨R, hR, hCyl, hDepth, rfl⟩
  · obtain ⟨hl, hw⟩ := taggedTransaction_fits_smallSocietyWordBound hT
    exact ⟨0 :: T.encode, Or.inl ⟨T, hT, hCrook, hLen, rfl⟩, hl, hw⟩
  · obtain ⟨R', hR', hCyl', hDepth', hl, hw⟩ := exists_bounded_rendition hS hR hCyl hDepth
    exact ⟨1 :: R'.encode, Or.inr ⟨R', hR', hCyl', hDepth', rfl⟩, hl, hw⟩

end MinorDecomp
