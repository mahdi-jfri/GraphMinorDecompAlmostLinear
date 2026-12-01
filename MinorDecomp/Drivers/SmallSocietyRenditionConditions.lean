module

public import MinorDecomp.Drivers.SmallSocietyFaceDistinct
public import MinorDecomp.Drivers.SmallSocietyPackedCells
public import MinorDecomp.Drivers.SmallSocietyOwnershipScan

/-!
# Combining the tests for a cylindrical rendition

The flag tables have already passed the map checks. The remaining scans
decide the local conditions of Section 4 and the graph-wide coverage and
face conditions.
-/

@[expose] public section

namespace MinorDecomp

/-- The remaining acceptance tests after validating the node map. -/
def decodedRenditionOK (S : Society) (R : Rendition) (depth : ℕ) : Prop :=
  (∃ ho : R.outer < R.map.F, R.map.AppearsAround ⟨R.outer, ho⟩ S.sites) ∧
  packedCellsOK S.graph R.map R.cells R.center depth ∧
  (∀ (ho : R.outer < R.map.F) (hc : ∀ c ∈ R.cells, c.face < R.map.F),
    (R.markedFaces ho hc).Pairwise (fun t s => ¬ R.map.SameFace s t)) ∧
  (∀ v < S.graph.n, renditionOwnerOK R.map R.cells v 0) ∧
  (∀ e < S.graph.m, renditionOwnerOK R.map R.cells e 1)

private theorem cell_forall_of_indices {cs : List Cell} {P : Cell → Prop}
    (h : ∀ (i : ℕ) (hi : i < cs.length), P cs[i]) : ∀ c ∈ cs, P c := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact h i hi

/-- Validating all packed cells gives a flag index in range for every cell. -/
theorem packedCellsOK_face_bounds {G : Graph} {M : NodeMap} {cs : List Cell} {center d : ℕ}
    (h : packedCellsOK G M cs center d) : ∀ c ∈ cs, c.face < M.F :=
  cell_forall_of_indices fun i hi => ((h.2 i hi).1.2.2.2.1).choose

/-- The complete conditions for a checked map give the cylindrical rendition
alternative in Theorem 2.2, with its requested depth bound. -/
theorem decodedRenditionOK_iff {S : Society} {R : Rendition} {d : ℕ}
    (hM : R.map.IsValid) (hEuler : R.map.eulerChar = 2)
    (hLabels : ∀ v, R.map.IsNode v → v < S.graph.n) :
    decodedRenditionOK S R d ↔ R.IsRendition S ∧ R.IsCylindrical ∧ R.DepthAtMost S d := by
  classical
  constructor
  · rintro ⟨⟨ho, hOuter⟩, hPacked, hDistinct, hV, hE⟩
    have hFaceBound := packedCellsOK_face_bounds hPacked
    have hFaceSep := (R.markedFaces_pairwise_iff ho hFaceBound).mp (hDistinct ho hFaceBound)
    have hLocal : ∀ c ∈ R.cells, ValidRenditionCell S.graph R.map c :=
      cell_forall_of_indices fun i hi => (hPacked.2 i hi).1
    have hVert := (R.vertexCoverage_iff S (fun c hc => (hLocal c hc).2.2.1)).mp
      (fun v hv hn => (hV v hv).resolve_left (fun h => hn h.2))
    have hEdge : ∀ e < S.graph.m, ∃ i : Fin R.cells.length, e ∈ R.cells[i].edges ∧
        ∀ j : Fin R.cells.length, e ∈ R.cells[j].edges → j = i := by
      intro e he
      have h := (hE e he).resolve_left (by simp)
      simpa [cellMemberWords] using (cellOwners_eq_one_iff _ _ _).mp h
    refine ⟨⟨hM, hEuler, hLabels, ⟨ho, hOuter⟩, ?_, ?_, hFaceSep.2, ?_,
        hEdge, hVert.1, ?_, hVert.2⟩, ⟨hPacked.1, ?_⟩, ?_⟩
    · intro c hc
      have h := hLocal c hc
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · intro c hc h₁ _
      exact hFaceSep.1 c hc h₁
    · exact fun c hc => (hLocal c hc).2.2.2.2
    · exact cell_forall_of_indices (fun i hi => (hPacked.2 i hi).2.2.2)
    · intro i hne
      exact (hPacked.2 i i.isLt).2.1 (by simp [nonCenterBit, hne])
    · exact cell_forall_of_indices (fun i hi => (hPacked.2 i hi).2.2.1)
  · rintro ⟨hR, hCyl, hDepth⟩
    obtain ⟨_, _, _, hOuter, hLocal, hOuterSep, hCellsSep, hEs, hEOwn, hVCov, hVPort, hVShared⟩ := hR
    refine ⟨hOuter, ⟨hCyl.1, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi
      have hm : R.cells[i] ∈ R.cells := List.getElem_mem hi
      have h := hLocal _ hm
      refine ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hEs _ hm⟩, ?_, hDepth _ hm, hVPort _ hm⟩
      intro hOrd
      apply hCyl.2 ⟨i, hi⟩
      intro hEq
      change i = R.center at hEq
      simp [nonCenterBit, hEq] at hOrd
    · intro ho hc
      exact (R.markedFaces_pairwise_iff ho hc).mpr ⟨fun c hc' h => hOuterSep c hc' h ho, hCellsSep⟩
    · intro v hv
      by_cases hn : R.map.IsNode v
      · exact Or.inl ⟨rfl, hn⟩
      · exact Or.inr ((R.vertexCoverage_iff S (fun c hc => (hLocal c hc).2.2.1)).mpr
          ⟨hVCov, hVShared⟩ v hv hn)
    · intro e he
      refine Or.inr ((cellOwners_eq_one_iff _ _ _).mpr ?_)
      simpa [cellMemberWords] using hEOwn e he

end MinorDecomp
