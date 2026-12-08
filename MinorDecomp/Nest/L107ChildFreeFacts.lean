module

public import MinorDecomp.Nest.L107ChildMasks
public import MinorDecomp.Nest.L107ChildHostMath
public import MinorDecomp.Nest.L107ChildPrepSets
public import MinorDecomp.Nest.L107ChildPrepSetsV
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Facts for the free vertices and edges of the children step

The children step lists the vertices and the edges of the inner region that the assignment
leaves free (`BandSphereData.freeV`, `BandSphereData.freeE`). It uses the procedures that list
the vertices and the edges of a vortex cell (`l107BuildHoleV`, `l107BuildHoleE`), with the opening
word `0` (no opening) and a mask of zeros in place of the mask of the core. Here we show that
these procedures then list the free vertices and edges (`L107ChildIn.freeV_iff`,
`L107ChildIn.freeE_iff`), and we cut the free memory of the step into its regions.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

public section

/-- The free memory of the free step: two words, the two lists, the three masks, the opening
words, and the scratch of the two list procedures. -/
@[expose] def l107ChildFreeSize (nV nE : ℕ) : ℕ := 2 + 6 * nV + 6 * nE

/-- The free memory of the free step, cut into its ten regions. -/
theorem l107cm_free_split10 (a nV nE : ℕ) :
    Assn.free a (l107ChildFreeSize nV nE) =
      Assn.free a 2 *
        Assn.free (a + 2) nV *
        Assn.free (a + (2 + nV)) nE *
        Assn.free (a + (2 + nV + nE)) (nV + nE + nV) *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV))) nV *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV) + nV)) nV *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV) + nV + nV)) nV *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV) + nV + nV + nV)) (nE + nE) *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV) + nV + nV + nV + (nE + nE))) nE *
        Assn.free (a + (2 + nV + nE + (nV + nE + nV) + nV + nV + nV + (nE + nE) + nE)) nE := by
  rw [show l107ChildFreeSize nV nE =
    2 + nV + nE + (nV + nE + nV) + nV + nV + nV + (nE + nE) + nE + nE by
    unfold l107ChildFreeSize; wr_omega]
  rw [Assn.free_add' a (2 + nV + nE + (nV + nE + nV) + nV + nV + nV + (nE + nE) + nE) nE,
    Assn.free_add' a (2 + nV + nE + (nV + nE + nV) + nV + nV + nV + (nE + nE)) nE,
    Assn.free_add' a (2 + nV + nE + (nV + nE + nV) + nV + nV + nV) (nE + nE),
    Assn.free_add' a (2 + nV + nE + (nV + nE + nV) + nV + nV) nV,
    Assn.free_add' a (2 + nV + nE + (nV + nE + nV) + nV) nV,
    Assn.free_add' a (2 + nV + nE + (nV + nE + nV)) nV,
    Assn.free_add' a (2 + nV + nE) (nV + nE + nV),
    Assn.free_add' a (2 + nV) nE,
    Assn.free_add' a 2 nV]

/-- A list of zeros has only zeros. -/
theorem l107cm_replicate_getD (N v : ℕ) : (List.replicate N 0).getD v 0 = 0 := by
  simp

/-- Each word of a mask is `0` or `1`. -/
theorem l107cm_setMask_bit (N : ℕ) (X : Set ℕ) :
    ∀ v < N, (setMask N X).getD v 0 = 0 ∨ (setMask N X).getD v 0 = 1 := by
  intro v hv
  rw [Lemma107PlanarInput.setMask_getD hv]
  split_ifs <;> simp

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The free vertices are those that `l107BuildHoleV` lists with the opening word `0` and a mask
of zeros in place of the mask of the core. -/
theorem freeV_iff : ∀ v < x.idx.I.S.graph.n,
    v ∈ x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side ↔
      ((setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)).getD v 0 = 0 ∧
        (List.replicate x.idx.I.S.graph.n 0).getD v 0 = 1) ∨
      ((setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)).getD v 0 = 1 ∧
        (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)).getD v 0 = 0 ∧
        (sideWords x.idx.I.S.graph.n x.idx.side).getD v 0 = 0) := by
  intro v hv
  rw [Lemma107PlanarInput.setMask_getD hv, Lemma107PlanarInput.setMask_getD hv,
    l107Child_sideWords_getD _ hv, l107cm_replicate_getD]
  simp only [BandSphereData.freeV, Set.mem_ofPred_eq, Finset.mem_coe]
  rcases hs : x.idx.side v with _ | o
  · by_cases h1 : v ∈ x.idx.d.regV x.idx.m <;> by_cases h2 : v ∈ x.idx.Z₂l.toFinset <;>
      simp [h1, h2]
  · by_cases h1 : v ∈ x.idx.d.regV x.idx.m <;> by_cases h2 : v ∈ x.idx.Z₂l.toFinset <;>
      simp [h1, h2]

/-- The ends of an edge of the inner region are vertices of the graph. -/
theorem regE_ends_lt : ∀ e (he : e < x.idx.I.S.graph.m),
    (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)).getD e 0 = 1 →
      (x.idx.I.S.graph.edge ⟨e, he⟩).1 < x.idx.I.S.graph.n ∧
        (x.idx.I.S.graph.edge ⟨e, he⟩).2 < x.idx.I.S.graph.n := by
  intro e he h1
  rw [Lemma107PlanarInput.setMask_getD he] at h1
  split_ifs at h1 with hr
  · obtain ⟨_, hu, hv⟩ := x.idx.d.regE_ends hr
    exact ⟨(x.idx.d.regV_lt_Z hu).1, (x.idx.d.regV_lt_Z hv).1⟩

/-- The free edges are those that `l107BuildHoleE` lists with the opening word `0` and a mask of
zeros in place of the mask of the core. -/
theorem freeE_iff : ∀ e (he : e < x.idx.I.S.graph.m),
    e ∈ x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side ↔
      ((setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)).getD e 0 = 0 ∧
        (List.replicate x.idx.I.S.graph.m 0).getD e 0 = 1) ∨
      ((setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)).getD e 0 = 1 ∧
        (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)).getD
          (x.idx.I.S.graph.edge ⟨e, he⟩).1 0 = 0 ∧
        (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)).getD
          (x.idx.I.S.graph.edge ⟨e, he⟩).2 0 = 0 ∧
        (sideWords x.idx.I.S.graph.n x.idx.side).getD (x.idx.I.S.graph.edge ⟨e, he⟩).1 0 =
          0) := by
  intro e he
  have hex : (∃ h : e < x.idx.I.S.graph.m,
      (x.idx.I.S.graph.edge ⟨e, h⟩).1 ∉ x.idx.Z₂l.toFinset ∧
      (x.idx.I.S.graph.edge ⟨e, h⟩).2 ∉ x.idx.Z₂l.toFinset ∧
      x.idx.side (x.idx.I.S.graph.edge ⟨e, h⟩).1 = none) ↔
      ((x.idx.I.S.graph.edge ⟨e, he⟩).1 ∉ x.idx.Z₂l.toFinset ∧
      (x.idx.I.S.graph.edge ⟨e, he⟩).2 ∉ x.idx.Z₂l.toFinset ∧
      x.idx.side (x.idx.I.S.graph.edge ⟨e, he⟩).1 = none) :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩
  rw [l107cm_replicate_getD]
  simp only [BandSphereData.freeE, Set.mem_ofPred_eq]
  rw [hex]
  by_cases hr : e ∈ x.idx.d.regE x.idx.m
  · obtain ⟨_, hu, hv⟩ := x.idx.d.regE_ends hr
    have hu' : (x.idx.I.S.graph.edge ⟨e, he⟩).1 < x.idx.I.S.graph.n := (x.idx.d.regV_lt_Z hu).1
    have hv' : (x.idx.I.S.graph.edge ⟨e, he⟩).2 < x.idx.I.S.graph.n := (x.idx.d.regV_lt_Z hv).1
    rw [Lemma107PlanarInput.setMask_getD he, Lemma107PlanarInput.setMask_getD hu',
      Lemma107PlanarInput.setMask_getD hv', l107Child_sideWords_getD _ hu']
    simp only [hr, ite_true, Finset.mem_coe]
    rcases x.idx.side (x.idx.I.S.graph.edge ⟨e, he⟩).1 with _ | o
    · by_cases h1 : (x.idx.I.S.graph.edge ⟨e, he⟩).1 ∈ x.idx.Z₂l.toFinset <;>
        by_cases h2 : (x.idx.I.S.graph.edge ⟨e, he⟩).2 ∈ x.idx.Z₂l.toFinset <;>
        simp [h1, h2]
    · simp
  · rw [Lemma107PlanarInput.setMask_getD he]
    simp [hr]

end L107ChildIn

end

end MinorDecomp
