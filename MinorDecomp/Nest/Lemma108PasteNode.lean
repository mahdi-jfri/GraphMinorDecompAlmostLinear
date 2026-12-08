module

public import MinorDecomp.Nest.Lemma108PasteChain
import MinorDecomp.Wram.FastArithHook

/-!
# The result of the two pastes is an answer of the parent

`l108_paste_nodeAnswer`: the result `R2` of the two pastes of `pasteEntry` (`l108Idx1`, `l108Idx2`)
starts with the cell on the outer face, and read as a disk rendition (`SurfaceRendition.toDisk`)
it is an answer of the parent (`IsNodeAnswer`), with the deleted vertices of the split, then the
images of those of child 1 and of child 2. This is the conclusion of the pasting step in the proof
of Lemma 10.2, with the bounds that the program of Lemma 10.2 asks.
-/

namespace MinorDecomp

@[expose] public section

section Node

variable {S S₁ S₂ : Society} {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ}
  {emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁} {emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂}
  {vl₁ el₁ vl₂ el₂ : List ℕ}

/-- The deleted vertices of the parent: those of the split, then the images `Zh₁` and `Zh₂` of
those of the children. They are distinct, since the vertices of the children in `G` are disjoint
and are not deleted by the split, and they are not society vertices, since a society vertex in a
hole is a society vertex of the child. -/
theorem l108_zall {Zl : List ℕ}
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Zl.toFinset}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Zl.toFinset ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Zl.toFinset}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (hZl : Zl.Nodup) (hZdel : ∀ z ∈ Zl.toFinset, z < S.graph.n ∧ z ∉ S.sites)
    {Zh₁ Zh₂ : List ℕ} (hZh1 : ∀ z ∈ Zh₁, z ∈ V₁ ∧ z ∉ Ω₁) (hZh2 : ∀ z ∈ Zh₂, z ∈ V₂ ∧ z ∉ Ω₂)
    (hnd1 : Zh₁.Nodup) (hnd2 : Zh₂.Nodup) :
    (Zl ++ Zh₁ ++ Zh₂).Nodup ∧
    (Zl ++ Zh₁ ++ Zh₂).toFinset.card = Zl.length + Zh₁.length + Zh₂.length ∧
    ∀ z ∈ (Zl ++ Zh₁ ++ Zh₂).toFinset, z < S.graph.n ∧ z ∉ S.sites := by
  classical
  have hsite : ∀ v ∈ S.sites, D.map.IsNode v :=
    fun v hv => NodeMap.isNode_of_appearsAround D.houter hv
  have hnd : (Zl ++ Zh₁ ++ Zh₂).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hZl, hnd1, fun a ha b hb hab => ?_⟩, hnd2, fun a ha b hb hab => ?_⟩
    · exact (D.hV1_sub (hZh1 b hb).1).2 (List.mem_toFinset.mpr (hab ▸ ha))
    · rcases List.mem_append.mp ha with ha | ha
      · exact (D.hV2_sub (hZh2 b hb).1).2 (List.mem_toFinset.mpr (hab ▸ ha))
      · exact Set.disjoint_left.mp D.hV12_disj (hZh1 a ha).1 (hab ▸ (hZh2 b hb).1)
  refine ⟨hnd, by rw [List.toFinset_card_of_nodup hnd, List.length_append, List.length_append],
    fun z hz => ?_⟩
  rcases List.mem_append.mp (List.mem_toFinset.mp hz) with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact hZdel z (List.mem_toFinset.mpr hz)
    · exact ⟨(D.hV1_sub (hZh1 z hz).1).1,
        fun hs => (hZh1 z hz).2 (D.hnode_V1 z (hZh1 z hz).1 (hsite z hs))⟩
  · exact ⟨(D.hV2_sub (hZh2 z hz).1).1,
      fun hs => (hZh2 z hz).2 (D.hnode_V2 z (hZh2 z hz).1 (hsite z hs))⟩

set_option maxHeartbeats 2000000 in
/-- **The two pastes give an answer of the parent.** Here `R1` is the result of the first paste
and `R2` that of the second (`IsCellPasteResultT`). `R2` starts with the cell on the outer face,
and its disk rendition is an answer of the parent with at most `|Z| + del1 + del2` deleted
vertices, breadth at most `br1 + br2` and depth at most `dep`. -/
theorem l108_paste_nodeAnswer (hS : S.IsValid) (hS₁ : S₁.IsValid) (hS₂ : S₂.IsValid)
    {Zl : List ℕ}
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Zl.toFinset}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Zl.toFinset ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Zl.toFinset}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (hZl : Zl.Nodup) (hZdel : ∀ z ∈ Zl.toFinset, z < S.graph.n ∧ z ∉ S.sites)
    (h₁ : emb₁.IsListedBy vl₁ el₁) (h₂ : emb₂.IsListedBy vl₂ el₂)
    {Z₁ Z₂ : List ℕ} {R₁ R₂ : Rendition} {del1 del2 br1 br2 dep r₁ r₂ : ℕ}
    (hZ1 : Z₁.Nodup) (hZ1c : Z₁.toFinset.card ≤ del1)
    (hZ1ok : ∀ z ∈ Z₁.toFinset, z < S₁.graph.n ∧ z ∉ S₁.sites)
    (hR₁ : R₁.IsRenditionAfterDelete S₁ Z₁.toFinset) (hb₁ : R₁.breadth ≤ br1)
    (hd₁ : R₁.DepthAtMostOn S₁.graph dep) (hdisj₁ : R₁.ClosedVortexDisksDisjoint)
    (hZ2 : Z₂.Nodup) (hZ2c : Z₂.toFinset.card ≤ del2)
    (hZ2ok : ∀ z ∈ Z₂.toFinset, z < S₂.graph.n ∧ z ∉ S₂.sites)
    (hR₂ : R₂.IsRenditionAfterDelete S₂ Z₂.toFinset) (hb₂ : R₂.breadth ≤ br2)
    (hd₂ : R₂.DepthAtMostOn S₂.graph dep) (hdisj₂ : R₂.ClosedVortexDisksDisjoint)
    {R1 R2 : SurfaceRendition}
    (hT1 : IsCellPasteResultT (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁) R1)
    (hT2 : IsCellPasteResultT (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂) R2) :
    (∃ f rest, R2.cells = l108OuterCell S.sites f :: rest) ∧
    IsNodeAnswer S (Zl.toFinset.card + del1 + del2) (br1 + br2) dep
      (encodeDeletedRendition (Zl ++ Z₁.map (vl₁.getD · 0) ++ Z₂.map (vl₂.getD · 0))
        R2.toDisk) := by
  classical
  obtain ⟨-, heu1, hbr1, hdep1, hdisj1', hZh1, hnd1⟩ :=
    l108_child_facts hS₁ h₁ hZ1ok hR₁ hd₁ hdisj₁
  obtain ⟨-, heu2, hbr2, hdep2, hdisj2', hZh2, hnd2⟩ :=
    l108_child_facts hS₂ h₂ hZ2ok hR₂ hd₂ hdisj₂
  obtain ⟨f0, fc, hc1, -, he1, -, t12, t13⟩ := hT1
  obtain ⟨g0, gc, hc2, hR2, he2, t21, t22, t23⟩ := hT2
  wr_set C1 := R₁.relabel (vl₁.getD · 0) (el₁.getD · 0) with hC1
  wr_set C2 := R₂.relabel (vl₂.getD · 0) (el₂.getD · 0) with hC2
  wr_set Zh₁ := Z₁.map (vl₁.getD · 0) with hZh₁
  wr_set Zh₂ := Z₂.map (vl₂.getD · 0) with hZh₂
  -- The cells of the two results.
  have hc1' : R1.cells = Cell.withFace f0 (l108OuterCell S.sites D.outer.1) ::
      Cell.withFace f0 ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩ ::
      (D.cells.map (Cell.withFace f0) ++ C1.cells.map (Cell.withFace fc)) := by
    rw [hc1]; rfl
  have her1 : R1.cells.eraseIdx 1 = Cell.withFace f0 (l108OuterCell S.sites D.outer.1) ::
      (D.cells.map (Cell.withFace f0) ++ C1.cells.map (Cell.withFace fc)) := by
    rw [hc1']; rfl
  wr_set tail := (D.cells.map (Cell.withFace f0) ++ C1.cells.map (Cell.withFace fc)).map
    (Cell.withFace g0) ++ C2.cells.map (Cell.withFace gc) with htail
  have hc2' : R2.cells = l108OuterCell S.sites (g0 (f0 D.outer.1)) :: tail := by
    rw [hc2, pasteCells_eq_withFace]
    change (R1.cells.eraseIdx 1).map (Cell.withFace g0) ++ C2.cells.map (Cell.withFace gc) = _
    rw [her1]; rfl
  have hcells : R2.toDisk.cells = tail := by simp [SurfaceRendition.toDisk, hc2']
  -- The Euler characteristic.
  have heuler : R2.map.eulerChar = 2 := by
    have e1 : R1.map.eulerChar = D.map.eulerChar + C1.map.eulerChar - 2 := he1
    have e2 : R2.map.eulerChar = R1.map.eulerChar + C2.map.eulerChar - 2 := he2
    rw [e2, e1, D.heuler, heu1, heu2]; norm_num
  -- A disk rendition of `S - Z`.
  have hR2' : R2.IsRenditionOn S.graph
      (((Finset.range S.graph.n \ Zl.toFinset) \ Zh₁.toFinset) \ Zh₂.toFinset) := hR2
  have hRd := SurfaceRendition.toDisk_isRenditionOn hR2' heuler hc2'
  have hmem : ∀ v, v ∈ ((Finset.range S.graph.n \ Zl.toFinset) \ Zh₁.toFinset) \ Zh₂.toFinset ↔
      v < S.graph.n ∧ v ∉ (Zl ++ Zh₁ ++ Zh₂).toFinset := by
    intro v
    simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, List.mem_append]
    tauto
  have hRad : R2.toDisk.IsRenditionAfterDelete S (Zl ++ Zh₁ ++ Zh₂).toFinset := by
    have hVeq : {v | v ∈ ((Finset.range S.graph.n \ Zl.toFinset) \ Zh₁.toFinset) \
        Zh₂.toFinset} = {v | v < S.graph.n ∧ v ∉ (Zl ++ Zh₁ ++ Zh₂).toFinset} := by
      ext v; simp only [Set.mem_ofPred_eq, hmem]
    have hEeq : {j | ∃ h : j < S.graph.m,
          (S.graph.edge ⟨j, h⟩).1 ∈ ((Finset.range S.graph.n \ Zl.toFinset) \ Zh₁.toFinset) \
            Zh₂.toFinset ∧
          (S.graph.edge ⟨j, h⟩).2 ∈ ((Finset.range S.graph.n \ Zl.toFinset) \ Zh₁.toFinset) \
            Zh₂.toFinset} =
        {j | ∃ h : j < S.graph.m, (S.graph.edge ⟨j, h⟩).1 ∉ (Zl ++ Zh₁ ++ Zh₂).toFinset ∧
          (S.graph.edge ⟨j, h⟩).2 ∉ (Zl ++ Zh₁ ++ Zh₂).toFinset} := by
      ext j
      simp only [Set.mem_ofPred_eq, hmem]
      constructor
      · rintro ⟨h, ⟨-, h1⟩, ⟨-, h2⟩⟩
        exact ⟨h, h1, h2⟩
      · rintro ⟨h, h1, h2⟩
        have hends : (S.graph.edge ⟨j, h⟩).1 < S.graph.n ∧ (S.graph.edge ⟨j, h⟩).2 < S.graph.n :=
          hS.1 _ (List.getElem_mem h)
        exact ⟨h, ⟨hends.1, h1⟩, ⟨hends.2, h2⟩⟩
    unfold Rendition.IsRenditionAfterDelete
    rw [← hVeq, ← hEeq]
    exact hRd
  -- The breadth.
  have hbr : R2.toDisk.breadth ≤ br1 + br2 := by
    have hD0 : (D.cells.filter fun c => decide (4 ≤ c.ports.length)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro c hc
      have := D.hord c hc
      simp only [decide_eq_true_eq, not_le]
      wr_omega
    unfold Rendition.breadth at hbr1 hbr2 hb₁ hb₂ ⊢
    rw [hcells, htail]
    simp only [List.map_append, List.filter_append, List.length_append, l108_filter_withFace]
    wr_omega
  -- The depth.
  have hdep : R2.toDisk.DepthAtMostOn S.graph dep := by
    intro c hc h4 T hT
    rw [hcells] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        have := D.hord d hd
        exact absurd h4 (by simp only [Cell.withFace]; wr_omega)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact hdep1 k hk h4 T hT
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      exact hdep2 k hk h4 T hT
  -- The closed vortex disks are disjoint.
  have hdisj : R2.toDisk.ClosedVortexDisksDisjoint := by
    refine Rendition.closedVortexDisksDisjoint_of hRd.2.2.2.2.2.2.1 ?_
    have hclass : ∀ c ∈ R2.toDisk.cells, 4 ≤ c.ports.length →
        (∃ k ∈ C1.cells, c = (k.withFace fc).withFace g0) ∨
          (∃ k ∈ C2.cells, c = k.withFace gc) := by
      intro c hc h4
      rw [hcells] at hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
          have := D.hord d hd
          exact absurd h4 (by simp only [Cell.withFace]; wr_omega)
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          exact Or.inl ⟨k, hk, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
        exact Or.inr ⟨k, hk, rfl⟩
    have hmem1 : ∀ k ∈ C1.cells, k.withFace fc ∈ R1.cells.eraseIdx 1 := by
      intro k hk
      rw [her1]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hk))
    have h12 : ∀ k ∈ C1.cells, ∀ k₂ ∈ C2.cells,
        ¬ R2.map.CellsTouch ((k.withFace fc).withFace g0) (k₂.withFace gc) := by
      intro k hk k₂ hk₂ ht
      have ht1 : R1.map.CellsTouch (k.withFace fc)
          (Cell.withFace f0 ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩) := by
        have := t23 _ (hmem1 k hk) k₂ hk₂ ht
        have hi : 1 < R1.cells.length := by rw [hc1']; simp
        have hcell : (l108Idx2 S Zl.toFinset R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ r₂).cell =
            Cell.withFace f0 ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩ := by
          rw [CellPasteIdx.cell_eq _ hi]
          change R1.cells[1] = _
          simp only [hc1', List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hcell] at this
        exact this
      have ht0 := t13 ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩ (by simp [l108Idx1, l108GlueRend]) k hk ht1.symm
      have hcell1 : (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁).cell = ⟨Ω₁, vl₁, el₁, D.hole₁.1⟩ := by
        rw [CellPasteIdx.cell_eq _ (by simp [l108Idx1, l108GlueRend])]
        rfl
      rw [hcell1] at ht0
      obtain ⟨_, _, z₁, z₂, hz1, hz2, hv⟩ := ht0
      exact D.hholes_disj z₂ z₁ hz2 hz1 (Map.sameVertex_symm hv)
    intro c hc c' hc' h4 h4' ht
    rcases hclass c hc h4 with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
      rcases hclass c' hc' h4' with ⟨k', hk', rfl⟩ | ⟨k', hk', rfl⟩
    · have := t12 k hk k' hk' (t21 _ (hmem1 k hk) _ (hmem1 k' hk') ht)
      rw [Rendition.eq_of_cellsTouch hdisj1' hk hk' h4 h4' this]
    · exact absurd ht (h12 k hk k' hk')
    · exact absurd ht.symm (h12 k' hk' k hk)
    · rw [Rendition.eq_of_cellsTouch hdisj2' hk hk' h4 h4' (t22 k hk k' hk' ht)]
  -- The deleted vertices.
  obtain ⟨hnd, hcard, hok⟩ := l108_zall D hZl hZdel hZh1 hZh2 (hnd1 hZ1) (hnd2 hZ2)
  refine ⟨⟨_, _, hc2'⟩, Zl ++ Zh₁ ++ Zh₂, R2.toDisk, rfl, hnd, ?_, hok, hRad, hbr, hdep, hdisj⟩
  rw [hcard]
  have e0 : Zl.length = Zl.toFinset.card := (List.toFinset_card_of_nodup hZl).symm
  have e1 : Zh₁.length = Z₁.toFinset.card := by
    rw [hZh₁, List.length_map, List.toFinset_card_of_nodup hZ1]
  have e2 : Zh₂.length = Z₂.toFinset.card := by
    rw [hZh₂, List.length_map, List.toFinset_card_of_nodup hZ2]
  wr_omega

end Node

end

end MinorDecomp
