module

public import MinorDecomp.Nest.Lemma108PasteGlue
public import MinorDecomp.Nest.Lemma102Contract
import MinorDecomp.Wram.FastArithHook

/-!
# The two pastes of `pasteEntry` give an answer of the parent

The entry `pasteEntry` of the program of Lemma 10.8 pastes the answer of child 1 into the cell on
hole 1 of the glue rendition (`l108Idx1`), then the answer of child 2 into the cell on hole 2 of
the result (`l108Idx2`), and then reads the result as a disk rendition, whose outer face is the
face of the first cell (`SurfaceRendition.toDisk`). This file shows that the result is an answer
of the parent (`IsNodeAnswer`), as in the proof of Lemma 10.2:

* the deleted vertices are those of the split and the images of those of the two children;
* the breadth is the sum of the breadths of the children, since the cells of the disk have at
  most three terminals;
* each vortex cell is a cell of a child, so the depth is that of the children;
* the closed vortex disks are disjoint: two vortex cells of one child touch only if they touched
  in the child (`IsCellPasteResultT`), and a vortex cell of child 1 touches one of child 2 only if
  the two holes touch, which they do not.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The answer of a child, moved into `G` -/

set_option maxHeartbeats 1000000 in
/-- **The answer of a child, moved into `G` by the lists**: a bordered rendition of the vertices
and edges of the child in `G`, after the deletion of the images `Zh` of the deleted vertices of the
child, with the same breadth, depth and disjoint closed vortex disks
(`Rendition.relabel_isRenditionOn`). The vertices of `Zh` are vertices of the child in `G` that
are not society vertices. -/
theorem l108_child_facts {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (hS : S_c.IsValid) {emb : SocietyEmbed S_c G V E Ω} {vl el : List ℕ}
    (h : emb.IsListedBy vl el) {Zc : List ℕ} {R : Rendition} {d : ℕ}
    (hZ : ∀ z ∈ Zc.toFinset, z < S_c.graph.n ∧ z ∉ S_c.sites)
    (hR : R.IsRenditionAfterDelete S_c Zc.toFinset) (hd : R.DepthAtMostOn S_c.graph d)
    (hdisj : R.ClosedVortexDisksDisjoint) :
    (R.relabel (vl.getD · 0) (el.getD · 0)).IsBorderedRenditionOn G
      {v | v ∈ vl ∧ v ∉ Zc.map (vl.getD · 0)}
      {j | j ∈ el ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Zc.map (vl.getD · 0) ∧
        (G.edge ⟨j, h⟩).2 ∉ Zc.map (vl.getD · 0)} Ω ∧
    (R.relabel (vl.getD · 0) (el.getD · 0)).map.eulerChar = 2 ∧
    (R.relabel (vl.getD · 0) (el.getD · 0)).breadth = R.breadth ∧
    (R.relabel (vl.getD · 0) (el.getD · 0)).DepthAtMostOn G d ∧
    (R.relabel (vl.getD · 0) (el.getD · 0)).ClosedVortexDisksDisjoint ∧
    (∀ z ∈ Zc.map (vl.getD · 0), z ∈ V ∧ z ∉ Ω) ∧
    (Zc.Nodup → (Zc.map (vl.getD · 0)).Nodup) := by
  classical
  have hZlt : ∀ z ∈ Zc.toFinset, z < S_c.graph.n := fun z hz => (hZ z hz).1
  obtain ⟨hR', hb, hd', hdisj', -⟩ :=
    Rendition.relabel_isRenditionOn (emb.ofLists h hS) hZlt hR hd hdisj
  have hmemZ : ∀ v, v ∈ Zc.toFinset.image (fun u => vl.getD u 0) ↔
      v ∈ Zc.map (vl.getD · 0) := by
    intro v; simp
  have hvl := SocietyEmbed.mem_vl_iff h
  have hel := SocietyEmbed.mem_el_iff h
  have hR'' : (R.relabel (vl.getD · 0) (el.getD · 0)).IsRenditionOn G
      {v | v ∈ vl ∧ v ∉ Zc.map (vl.getD · 0)}
      {j | j ∈ el ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Zc.map (vl.getD · 0) ∧
        (G.edge ⟨j, h⟩).2 ∉ Zc.map (vl.getD · 0)} Ω := by
    have hVeq : {v | v ∈ V ∧ v ∉ Zc.toFinset.image (fun u => vl.getD u 0)} =
        {v | v ∈ vl ∧ v ∉ Zc.map (vl.getD · 0)} := by
      ext v; simp only [Set.mem_ofPred_eq, hmemZ, hvl]
    have hEeq : {j | j ∈ E ∧ ∃ h : j < G.m,
          (G.edge ⟨j, h⟩).1 ∉ Zc.toFinset.image (fun u => vl.getD u 0) ∧
          (G.edge ⟨j, h⟩).2 ∉ Zc.toFinset.image (fun u => vl.getD u 0)} =
        {j | j ∈ el ∧ ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∉ Zc.map (vl.getD · 0) ∧
          (G.edge ⟨j, h⟩).2 ∉ Zc.map (vl.getD · 0)} := by
      ext j; simp only [Set.mem_ofPred_eq, hmemZ, hel]
    rw [← hVeq, ← hEeq]
    exact hR'
  refine ⟨⟨hR''.1, hR''.2.2⟩, hR''.2.1, hb, hd', hdisj', ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    have hun : u < S_c.graph.n := (hZ u (List.mem_toFinset.mpr hu)).1
    refine ⟨(emb.ofLists h hS).hv_img _ |>.mpr ⟨u, hun, rfl⟩, fun hΩ => ?_⟩
    rw [← (emb.ofLists h hS).hsites] at hΩ
    obtain ⟨u', hu', heq⟩ := List.mem_map.mp hΩ
    have : u' = u := (emb.ofLists h hS).hv_inj (hS.2.2 u' hu') hun heq
    exact (hZ u (List.mem_toFinset.mpr hu)).2 (this ▸ hu')
  · intro hnd
    refine hnd.map_on fun x hx y hy hxy => ?_
    exact (emb.ofLists h hS).hv_inj (hZ x (List.mem_toFinset.mpr hx)).1
      (hZ y (List.mem_toFinset.mpr hy)).1 hxy

/-! ## Vortex cells that touch -/

/-- In a rendition with disjoint closed vortex disks, two vortex cells that touch are equal. -/
theorem Rendition.eq_of_cellsTouch {R : Rendition} (h : R.ClosedVortexDisksDisjoint)
    {c c' : Cell} (hc : c ∈ R.cells) (hc' : c' ∈ R.cells) (h4 : 4 ≤ c.ports.length)
    (h4' : 4 ≤ c'.ports.length) (ht : R.map.CellsTouch c c') : c = c' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
  by_cases hij : i = j
  · subst hij; rfl
  · obtain ⟨hf, hf', z₁, z₂, h1, h2, hv⟩ := ht
    exact absurd hv
      (h ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) h4 h4' hf hf' z₁ z₂ h1 h2)

/-- The closed vortex disks of a rendition are disjoint when its cells are on distinct faces and
two vortex cells that touch are equal. -/
theorem Rendition.closedVortexDisksDisjoint_of {R : Rendition}
    (hdist : ∀ i j : Fin R.cells.length, i ≠ j → ∀ (hi : R.cells[i].face < R.map.F)
      (hj : R.cells[j].face < R.map.F),
      ¬ R.map.SameFace ⟨R.cells[i].face, hi⟩ ⟨R.cells[j].face, hj⟩)
    (h : ∀ c ∈ R.cells, ∀ c' ∈ R.cells, 4 ≤ c.ports.length → 4 ≤ c'.ports.length →
      R.map.CellsTouch c c' → c = c') : R.ClosedVortexDisksDisjoint := by
  intro i j hij h4 h4' hi hj z₁ z₂ h1 h2 hv
  have he := h _ (List.getElem_mem i.2) _ (List.getElem_mem j.2) h4 h4'
    ⟨hi, hj, z₁, z₂, h1, h2, hv⟩
  have hfe : (⟨R.cells[i].face, hi⟩ : Fin R.map.F) = ⟨R.cells[j].face, hj⟩ :=
    Fin.ext (congrArg Cell.face he)
  exact hdist i j hij hi hj (by rw [hfe]; exact Map.sameFace_refl _ _)

/-! ## A surface rendition read as a disk rendition -/

/-- The disk rendition of a surface rendition: the face of the first cell is the outer face, and
the other cells are the cells. -/
def SurfaceRendition.toDisk (R : SurfaceRendition) : Rendition :=
  ⟨R.map, (R.cells.headD ⟨[], [], [], 0⟩).face, R.cells.tail, 0⟩

set_option maxHeartbeats 1000000 in
/-- **A surface rendition of the sphere whose first cell is on the outer face is a disk
rendition.** The first cell has the society vertices `Ω` as terminals and vertices, and no edges. -/
theorem SurfaceRendition.toDisk_isRenditionOn {G : Graph} {V : Finset ℕ} {R : SurfaceRendition}
    {Ω : List ℕ} {f : ℕ} {rest : List Cell} (hR : R.IsRenditionOn G V)
    (he : R.map.eulerChar = 2) (hc : R.cells = l108OuterCell Ω f :: rest) :
    R.toDisk.IsRenditionOn G {v | v ∈ V}
      {j | ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∈ V ∧ (G.edge ⟨j, h⟩).2 ∈ V} Ω := by
  obtain ⟨M, cells⟩ := R
  simp only at hc
  subst hc
  obtain ⟨hv, hnode, hcells, hdist, hedges, hcov, hvcov, hport, hshared⟩ := hR
  obtain ⟨-, -, -, hf, hap⟩ := hcells _ List.mem_cons_self
  simp only [SurfaceRendition.toDisk, List.headD_cons, List.tail_cons]
  refine ⟨hv, he, hnode, ⟨hf, hap⟩, fun c hc => hcells c (List.mem_cons_of_mem _ hc), ?_, ?_,
    ?_, ?_, ?_, fun c hc => hport c (List.mem_cons_of_mem _ hc), ?_⟩
  · intro c hc hcf ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact hdist ⟨i + 1, by simp [hi]⟩ ⟨0, by simp⟩ (by simp [Fin.ext_iff]) hcf ho
  · intro i j hij hi hj
    exact hdist i.succ j.succ (fun e => hij (Fin.succ_injective _ e)) hi hj
  · intro c hc j hj
    obtain ⟨h, h1, h2⟩ := hedges c (List.mem_cons_of_mem _ hc) j hj
    obtain ⟨-, -, hvV, -⟩ := hcells c (List.mem_cons_of_mem _ hc)
    exact ⟨h, ⟨h, hvV _ h1, hvV _ h2⟩, h1, h2⟩
  · rintro j ⟨h, h1, h2⟩
    exact l108UniqueIn_of_cons (a := l108OuterCell Ω f) (by simp [l108OuterCell])
      (hcov ⟨j, h⟩ h1 h2)
  · intro v hv'
    rcases hvcov v hv' with h | ⟨c, hc, hvc⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl (NodeMap.isNode_of_appearsAround hap hvc)
      · exact Or.inr ⟨c, hc, hvc⟩
  · intro i j hij v hi hj
    exact hshared i.succ j.succ (fun e => hij (Fin.succ_injective _ e)) v hi hj

/-- Moving the faces of the cells does not change the number of vortex cells. -/
theorem l108_filter_withFace (l : List Cell) (f : ℕ → ℕ) :
    ((l.map (Cell.withFace f)).filter fun c => decide (4 ≤ c.ports.length)).length =
      (l.filter fun c => decide (4 ≤ c.ports.length)).length := by
  rw [List.filter_map, List.length_map]
  rfl

/-! ## The two pastes -/

/-- The index of the first paste: the answer `R₁` of child 1, with the deleted vertices `Z₁`, into
the cell on hole 1 (cell `2`) of the glue rendition. -/
def l108Idx1 {S : Society} {Z_del : Finset ℕ} {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ}
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (vl₁ el₁ vl₂ el₂ Z₁ : List ℕ) (R₁ : Rendition) (rem : ℕ) : CellPasteIdx where
  G := S.graph
  V := Finset.range S.graph.n \ Z_del
  R := l108GlueRend D vl₁ el₁ vl₂ el₂
  i₀ := 2
  Z := Z₁.map (vl₁.getD · 0)
  B := R₁
  vEmb := vl₁
  eEmb := el₁
  rem := rem

/-- The index of the second paste: the answer `R₂` of child 2, with the deleted vertices `Z₂`,
into the cell on hole 2 (cell `1`) of the result `R1` of the first paste. -/
def l108Idx2 (S : Society) (Z_del : Finset ℕ) (R1 : SurfaceRendition)
    (vl₁ vl₂ el₂ Z₁ Z₂ : List ℕ) (R₂ : Rendition) (rem : ℕ) : CellPasteIdx where
  G := S.graph
  V := (Finset.range S.graph.n \ Z_del) \ (Z₁.map (vl₁.getD · 0)).toFinset
  R := R1
  i₀ := 1
  Z := Z₂.map (vl₂.getD · 0)
  B := R₂
  vEmb := vl₂
  eEmb := el₂
  rem := rem

section Chain

variable {S S₁ S₂ : Society} {Z_del : Finset ℕ} {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ}
  {emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁} {emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂}
  {vl₁ el₁ vl₂ el₂ : List ℕ}

/-- **The first paste may be called.** -/
theorem l108_pre1 (hS : S.IsValid) (hS₁ : S₁.IsValid) (hS₂ : S₂.IsValid)
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (h₁ : emb₁.IsListedBy vl₁ el₁) (h₂ : emb₂.IsListedBy vl₂ el₂) {Z₁ : List ℕ}
    {R₁ : Rendition} {d : ℕ} (hZ1 : ∀ z ∈ Z₁.toFinset, z < S₁.graph.n ∧ z ∉ S₁.sites)
    (hR₁ : R₁.IsRenditionAfterDelete S₁ Z₁.toFinset) (hd₁ : R₁.DepthAtMostOn S₁.graph d)
    (hdisj₁ : R₁.ClosedVortexDisksDisjoint) (rem : ℕ) :
    CellPastePre (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ rem) := by
  obtain ⟨hB, -, -, -, -, hZh, -⟩ := l108_child_facts hS₁ h₁ hZ1 hR₁ hd₁ hdisj₁
  refine ⟨l108GlueRend_isRenditionOn hS hS₁ hS₂ D h₁ h₂, by simp [l108Idx1, l108GlueRend], ?_⟩
  exact ⟨D.hΩ₁_len, fun z hz => ⟨(SocietyEmbed.mem_vl_iff h₁ z).mpr (hZh z hz).1, (hZh z hz).2⟩,
    hB⟩

/-- **The second paste may be called**, on the result `R1` of the first. -/
theorem l108_pre2 (hS₂ : S₂.IsValid)
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (h₂ : emb₂.IsListedBy vl₂ el₂) {Z₁ Z₂ : List ℕ} {R₁ R₂ : Rendition} {d r₁ : ℕ}
    (hZ2 : ∀ z ∈ Z₂.toFinset, z < S₂.graph.n ∧ z ∉ S₂.sites)
    (hR₂ : R₂.IsRenditionAfterDelete S₂ Z₂.toFinset) (hd₂ : R₂.DepthAtMostOn S₂.graph d)
    (hdisj₂ : R₂.ClosedVortexDisksDisjoint) {R1 : SurfaceRendition}
    (hT1 : IsCellPasteResultT (l108Idx1 D vl₁ el₁ vl₂ el₂ Z₁ R₁ r₁) R1) (rem : ℕ) :
    CellPastePre (l108Idx2 S Z_del R1 vl₁ vl₂ el₂ Z₁ Z₂ R₂ rem) := by
  obtain ⟨hB, -, -, -, -, hZh, -⟩ := l108_child_facts hS₂ h₂ hZ2 hR₂ hd₂ hdisj₂
  obtain ⟨f0, fc, hc1, hR1, -⟩ := hT1
  have hc1' : R1.cells = Cell.withFace f0 (l108OuterCell S.sites D.outer.1) ::
      Cell.withFace f0 ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩ ::
      (D.cells.map (Cell.withFace f0) ++
        (R₁.relabel (vl₁.getD · 0) (el₁.getD · 0)).cells.map (Cell.withFace fc)) := by
    rw [hc1]; rfl
  refine ⟨hR1, by simp [l108Idx2, hc1'], ?_⟩
  simp only [l108Idx2, hc1', List.getElem_cons_succ, List.getElem_cons_zero, Cell.withFace]
  exact ⟨D.hΩ₂_len, fun z hz => ⟨(SocietyEmbed.mem_vl_iff h₂ z).mpr (hZh z hz).1, (hZh z hz).2⟩,
    hB⟩

end Chain

end

end MinorDecomp
