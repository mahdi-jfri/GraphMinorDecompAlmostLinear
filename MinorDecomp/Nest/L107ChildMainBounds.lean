module

public import MinorDecomp.Nest.L107ChildOpen
public import MinorDecomp.Nest.L107ChildFree
public import MinorDecomp.Nest.L107ChildHost
import MinorDecomp.Wram.FastArithHook

/-!
# Bounds for the time and memory of the children step

The children step must take time and memory at most `c (p, n)` times the length of its input
plus one, where the input is the input of Lemma 10.7, the drawing and the assignment. Here we
bound the time and memory of the two openings (`L107ChildIn.open_size_le`,
`L107ChildIn.open_cost_le`) and of the free step by `(n + 1)` times that length (`x.tot`), up to
constants. The lengths of the parts of the input that the step uses are at most the length of the
list that holds them (`L107ChildIn.cyl_le` and the next lemmas).
-/

namespace MinorDecomp

public section

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The length of the input of the children step plus one. -/
@[expose] noncomputable def tot : ℕ :=
  x.idx.I.enc.length + x.idx.d.words.length + x.idx.asgEnc.length + 1

/-- The words of the cylinder are at most the words of the input. -/
theorem cyl_le :
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length ≤
      x.idx.I.enc.length := by
  have hipl := x.in_parts_length
  have h := partStart_add_le x.idx.I.parts (i := 0) (by wr_omega)
  rw [x.in_getD_cyl] at h
  exact le_trans (by wr_omega) h

/-- The number of gap radial paths of an opening is at most the length of the input. -/
theorem gap_le (o : Fin BandKind.planar.openings) : x.idx.I.nG o ≤ x.idx.I.enc.length := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  have hipl := x.in_parts_length
  have h := partStart_add_le x.idx.I.parts (i := 5 + o.1) (by wr_omega)
  rw [x.in_getD_gap, List.length_ofFn] at h
  exact le_trans (by wr_omega) h

/-- The words of the sphere of an opening are at most the words of the drawing. -/
theorem sph_le (o : Fin BandKind.planar.openings) :
    (x.idx.d.sph o).words.length ≤ x.idx.d.words.length := by
  have ho := o.2
  simp only [BandKind.openings] at ho
  have hpl := x.dr_parts_length
  have h := partStart_add_le x.idx.d.parts (i := 11 + o.1) (by wr_omega)
  rw [x.dr_getD_sph] at h
  exact le_trans (by wr_omega) h

/-- The number of vertices is at most the length of the words of the drawing. -/
theorem nV_le : x.idx.I.S.graph.n ≤ x.idx.d.words.length := by
  have hpl := x.dr_parts_length
  have h := partStart_add_le x.idx.d.parts (i := 2) (by wr_omega)
  rw [x.dr_getD_Vout, Lemma107PlanarInput.setMask_length] at h
  exact le_trans (by wr_omega) h

/-- The number of edges is at most the length of the words of the drawing. -/
theorem nE_le : x.idx.I.S.graph.m ≤ x.idx.d.words.length := by
  have hpl := x.dr_parts_length
  have h := partStart_add_le x.idx.d.parts (i := 3) (by wr_omega)
  rw [x.dr_getD_Eout, Lemma107PlanarInput.setMask_length] at h
  exact le_trans (by wr_omega) h

/-- The words of the host are at most the words of the drawing. -/
theorem host_le : x.idx.d.host.encode.length ≤ x.idx.d.words.length := by
  have hpl := x.dr_parts_length
  have h := partStart_add_le x.idx.d.parts (i := 17 + 4 * (3 * x.idx.I.n + 2)) (by wr_omega)
  rw [x.dr_getD_host] at h
  exact le_trans (by wr_omega) h

/-- The length of the words of the assignment. -/
theorem asg_len : x.idx.asgEnc.length = 4 + x.idx.Z₂l.length + x.idx.I.S.graph.n := by
  simp [PlanarChildrenIdx.asgEnc, encParts_length, sideWords]
  wr_omega

/-- The memory of the step at one opening is at most `407 (n + 1)` times the length of the
input plus one. -/
theorem open_size_le (o : Fin BandKind.planar.openings) :
    l107ChildOpenSize x o ≤ 407 * ((x.idx.I.n + 1) * x.tot) := by
  have h1 := x.cyl_le
  have h2 := x.gap_le o
  have h3 := x.sph_le o
  have h4 := x.nV_le
  have h5 := x.nE_le
  have hs : (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
      (x.idx.d.sph o).words.length + x.idx.I.nG o + 1 ≤ 2 * x.tot := by
    unfold tot; wr_omega
  have hc : l107ChildCylCoreSpace x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) ≤ 400 * ((x.idx.I.n + 1) * x.tot) := by
    unfold l107ChildCylCoreSpace
    calc _ ≤ 200 * (x.idx.I.n + 1) * (2 * x.tot) := Nat.mul_le_mul_left _ hs
      _ = 400 * ((x.idx.I.n + 1) * x.tot) := by ring
  have ht : x.tot ≤ (x.idx.I.n + 1) * x.tot := Nat.le_mul_of_pos_left _ (by wr_omega)
  have htot : x.tot = x.idx.I.enc.length + x.idx.d.words.length + x.idx.asgEnc.length + 1 :=
    rfl
  unfold l107ChildOpenSize
  wr_omega

/-- The time of the step at one opening is at most `101000 (n + 1)` times the length of the
input plus one. -/
theorem open_cost_le (o : Fin BandKind.planar.openings) :
    l107ChildOpenCost x o ≤ 101000 * ((x.idx.I.n + 1) * x.tot) := by
  have h1 := x.cyl_le
  have h2 := x.gap_le o
  have h3 := x.sph_le o
  have h4 := x.nV_le
  have h5 := x.nE_le
  have h6 := x.asg_len
  have hs : (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
      (x.idx.d.sph o).words.length + x.idx.I.nG o + 1 ≤ 2 * x.tot := by
    unfold tot; wr_omega
  have hc : l107ChildCylCoreCost x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) ≤ 100000 * ((x.idx.I.n + 1) * x.tot) := by
    unfold l107ChildCylCoreCost
    calc _ ≤ 50000 * (x.idx.I.n + 1) * (2 * x.tot) := Nat.mul_le_mul_left _ hs
      _ = 100000 * ((x.idx.I.n + 1) * x.tot) := by ring
  have ht : x.tot ≤ (x.idx.I.n + 1) * x.tot := Nat.le_mul_of_pos_left _ (by wr_omega)
  have htot : x.tot = x.idx.I.enc.length + x.idx.d.words.length + x.idx.asgEnc.length + 1 :=
    rfl
  unfold l107ChildOpenCost l107ChildCylWordsCost l107ChildMasksCost
  wr_omega

/-- The time of the free step is at most `1000` times the length of the input plus one. -/
theorem free_cost_le :
    l107ChildFreeCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length ≤ 1000 * x.tot := by
  have h4 := x.nV_le
  have h5 := x.nE_le
  have h6 := x.asg_len
  unfold l107ChildFreeCost l107ChildMasksCost tot
  wr_omega

/-- The time of the host step is at most `8000` times the length of the input plus one. -/
theorem host_cost_le :
    l107ChildHostCost x.idx.d.host.encode.length x.idx.I.S.graph.n x.idx.I.S.graph.m ≤
      8000 * x.tot := by
  have h4 := x.nV_le
  have h5 := x.nE_le
  have h7 := x.host_le
  have hk : BandKind.planar.openings = 2 := rfl
  unfold l107ChildHostCost l107ChildHostFillCost tot
  rw [hk]
  wr_omega

end L107ChildIn

end

end MinorDecomp
