module

public import MinorDecomp.Nest.L107ChildMainAns
public import MinorDecomp.Nest.L107ChildPrepHelpers
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The masks of the planar children step

The core of the child cylinder reads three masks of length `|V(G)|` or `|E(G)|`: the vertices and
the edges of the inner region at the level `m` of the assignment, and the deletions `Z₂` of the
assignment. The drawing does not hold the region masks as parts. The inner region at level `m` is
the outstanding part together with the closed insides of both spheres at level `m - 1`
(`L107ChildIn.regV_mask`), so its mask is the union of three masks of the drawing (`l108PartsOr3`).
For `m = 0` it is the outstanding part alone, and the program takes the same mask three times.
The mask of the deletions marks the list `Z₂l` of the assignment in a zero mask
(`l107MarkSlice`).

`l107ChildMasks` writes the three masks one after the other, and `l107ChildMasks_meets` proves its
spec.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- Write the mask of the vertices and of the edges of the inner region at level `m`, and the mask
of the deletions, one after the other at `dst`. -/
wram_def l107ChildMasks (or3P markP : ℕ) (m, n, drP, asgP, nV, nE, dst) {
  g := 0 < m
  L := 3 * n + 2
  jV1 := 2 + g * (10 + m)
  jV2 := 2 + g * (10 + L + m)
  jE1 := 3 + g * (9 + 2 * L + m)
  jE2 := 3 + g * (9 + 3 * L + m)
  t := or3P(drP, 2, jV1, jV2, nV, dst)
  t := or3P(drP, 3, jE1, jE2, nE, dst + nV)
  zs := mem[asgP + 1]
  ze := mem[asgP + 2]
  t := markP(asgP, zs, ze - zs, dst + nV + nE)
  return 0
}

/-- The time of `l107ChildMasks`, for `nV` vertices, `nE` edges and `z` deletions. -/
def l107ChildMasksCost (nV nE z : ℕ) : ℕ := 80 * nV + 80 * nE + 50 * z + 400

/-- `l107ChildMasks` writes the three masks in the free memory at `dst`. -/
noncomputable def l107ChildMasksSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn D) where
  pre := fun x args => ⨆ (drP : ℕ) (asgP : ℕ) (dst : ℕ),
    ⌜args = [x.idx.m, x.idx.I.n, drP, asgP, x.idx.I.S.graph.n, x.idx.I.S.graph.m, dst] ∧
      drP + x.idx.d.words.length < 2 ^ w ∧ asgP + x.idx.asgEnc.length < 2 ^ w ∧
      dst + (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n) < 2 ^ w⌝ *
    Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.free dst (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n)
  post := fun x args v => ⨆ (drP : ℕ) (asgP : ℕ) (dst : ℕ),
    ⌜args = [x.idx.m, x.idx.I.n, drP, asgP, x.idx.I.S.graph.n, x.idx.I.S.graph.m, dst] ∧
      v = 0⌝ *
    Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.list dst (setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)) *
    Assn.list (dst + x.idx.I.S.graph.n) (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)) *
    Assn.list (dst + x.idx.I.S.graph.n + x.idx.I.S.graph.m)
      (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ))

end

public section

namespace L107ChildIn

variable {D : ℕ → ℕ} (x : L107ChildIn D)

/-- The indices of the masks that `l107ChildMasks` reads are parts of the drawing, and the masks
are long enough. -/
theorem masks_idx (g : ℕ) (hg : g = if 0 < x.idx.m then 1 else 0) :
    2 + g * (10 + (3 * x.idx.I.n + 2) + x.idx.m) < x.idx.d.parts.length ∧
      2 + g * (10 + x.idx.m) < x.idx.d.parts.length ∧
      3 + g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m) < x.idx.d.parts.length ∧
      3 + g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m) < x.idx.d.parts.length ∧
      x.idx.I.S.graph.n ≤ (x.idx.d.parts.getD 2 []).length ∧
      x.idx.I.S.graph.n ≤ (x.idx.d.parts.getD (2 + g * (10 + x.idx.m)) []).length ∧
      x.idx.I.S.graph.n ≤
        (x.idx.d.parts.getD (2 + g * (10 + (3 * x.idx.I.n + 2) + x.idx.m)) []).length ∧
      x.idx.I.S.graph.m ≤ (x.idx.d.parts.getD 3 []).length ∧
      x.idx.I.S.graph.m ≤
        (x.idx.d.parts.getD (3 + g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m)) []).length ∧
      x.idx.I.S.graph.m ≤
        (x.idx.d.parts.getD (3 + g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m)) []).length := by
  have hm := x.m_le
  have hpl := x.dr_parts_length
  have hV : (x.idx.d.parts.getD 2 []).length = x.idx.I.S.graph.n := by
    rw [x.dr_getD_Vout, Lemma107PlanarInput.setMask_length]
  have hE : (x.idx.d.parts.getD 3 []).length = x.idx.I.S.graph.m := by
    rw [x.dr_getD_Eout, Lemma107PlanarInput.setMask_length]
  by_cases h0 : 0 < x.idx.m
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    have hi : x.idx.m - 1 < 3 * x.idx.I.n + 2 := by wr_omega
    have h1 := Lemma107PlanarInput.parts_getD_insideV x.idx.d l107Op0 ⟨_, hi⟩
    have h2 := Lemma107PlanarInput.parts_getD_insideV x.idx.d l107Op1 ⟨_, hi⟩
    have h3 := Lemma107PlanarInput.parts_getD_insideE x.idx.d l107Op0 ⟨_, hi⟩
    have h4 := Lemma107PlanarInput.parts_getD_insideE x.idx.d l107Op1 ⟨_, hi⟩
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h1 h2 h3 h4
    rw [show 13 + (x.idx.m - 1) = 2 + 1 * (10 + x.idx.m) by wr_omega] at h1
    rw [show 13 + (3 * x.idx.I.n + 2 + (x.idx.m - 1)) =
      2 + 1 * (10 + (3 * x.idx.I.n + 2) + x.idx.m) by wr_omega] at h2
    rw [show 13 + 2 * (3 * x.idx.I.n + 2) + (x.idx.m - 1) =
      3 + 1 * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m) by wr_omega] at h3
    rw [show 13 + 2 * (3 * x.idx.I.n + 2) + (3 * x.idx.I.n + 2 + (x.idx.m - 1)) =
      3 + 1 * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m) by wr_omega] at h4
    rw [h1, h2, h3, h4]
    simp only [Lemma107PlanarInput.setMask_length]
    wr_omega
  · simp only [h0, ↓reduceIte] at hg
    subst hg
    simp only [Nat.zero_mul, Nat.add_zero]
    wr_omega

end L107ChildIn

set_option maxHeartbeats 1000000 in
/-- `l107ChildMasks` meets its spec, with `l108PartsOr3` and `l107MarkSlice` as its callees. -/
theorem l107ChildMasks_meets {w : ℕ} {D : ℕ → ℕ} {p : Program} {f or3P markP : ℕ}
    (hp : p.procs[f]? = some (l107ChildMasks or3P markP))
    (hor : Meets w p or3P ((l108PartsOr3Spec w).withCost fun x _ => 80 * x.2.2.2.2 + 60))
    (hmk : Meets w p markP ((l107MarkSliceSpec w).withCost fun s _ => l107MarkSliceCost s.len)) :
    Meets w p f ((l107ChildMasksSpec w D).withCost fun x _ =>
      l107ChildMasksCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length) := by
  sep_enter x with hdr hasg hdst
  dsimp only [l107ChildMasksCost] at *
  have hpl := x.dr_parts_length
  have hWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have hal : x.idx.asgEnc.length = 4 + x.idx.Z₂l.length + x.idx.I.S.graph.n := by
    simp [PlanarChildrenIdx.asgEnc, encParts_length, sideWords]
    wr_omega
  have hdr' : drP + (encParts x.idx.d.parts).length < 2 ^ w := hdr
  have hmc : l107MarkSliceCost x.idx.Z₂l.length = 50 * x.idx.Z₂l.length + 30 := rfl
  sep_apply (show Assn.list drP x.idx.d.words = Assn.list drP (encParts x.idx.d.parts) from rfl)
  sep_apply (Assn.free_add' dst (x.idx.I.S.graph.n + x.idx.I.S.graph.m) x.idx.I.S.graph.n)
  sep_apply (Assn.free_add' dst x.idx.I.S.graph.n x.idx.I.S.graph.m)
  have hw20 : 20 + 4 * (3 * x.idx.I.n + 2) < 2 ^ w := by wr_omega
  have hm := x.m_le
  sep_step; sep_step
  subst hL
  have hgl : g ≤ 1 := by rw [hg]; split_ifs <;> wr_omega
  have hg1 : g * (10 + x.idx.m) ≤ 10 + x.idx.m := by rw [hg]; split_ifs <;> wr_omega
  have hg2 : g * (10 + (3 * x.idx.I.n + 2) + x.idx.m) ≤ 10 + (3 * x.idx.I.n + 2) + x.idx.m := by
    rw [hg]; split_ifs <;> wr_omega
  have hg3 : g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m) ≤
      9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m := by
    rw [hg]; split_ifs <;> wr_omega
  have hg4 : g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m) ≤
      9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m := by
    rw [hg]; split_ifs <;> wr_omega
  iterate 4 sep_step
  obtain ⟨i1, i2, i3, i4, l1, l2, l3, l4, l5, l6⟩ := x.masks_idx g hg
  subst hjV1 hjV2 hjE1 hjE2
  sep_step from (x.idx.d.parts, 2, 2 + g * (10 + x.idx.m),
    2 + g * (10 + (3 * x.idx.I.n + 2) + x.idx.m), x.idx.I.S.graph.n)
  sep_step from (x.idx.d.parts, 3, 3 + g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m),
    3 + g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m), x.idx.I.S.graph.m)
  -- The deletions of the assignment.
  sep_step
  obtain rfl : zs = partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0 := by
    rw [hzs]; exact x.asg_get (by wr_omega) rfl _
  sep_step
  obtain rfl : ze = partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1 := by
    rw [hze]; exact x.asg_get (by wr_omega) rfl _
  have hz2len := x.z2_len
  have hzfit : partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0 +
      x.idx.Z₂l.length ≤ x.idx.asgEnc.length :=
    partStart_add_le [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] (i := 0) (by simp)
  have hzlt : ∀ t < x.idx.Z₂l.length, x.idx.asgEnc.getD
      (partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0 + t) 0 <
      (List.replicate x.idx.I.S.graph.n 0).length := by
    intro t ht
    rw [List.length_replicate]
    have h := encParts_getD_part [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] (i := 0)
      (j := t) (by simp) (by simpa using ht)
    rw [show x.idx.asgEnc = encParts [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side]
      from rfl, h]
    simp only [List.getD_cons_zero]
    rw [List.getD_eq_getElem _ _ ht]
    exact x.z2_lt _ (List.getElem_mem ht)
  sep_apply (show Assn.free (dst + x.idx.I.S.graph.n + x.idx.I.S.graph.m) x.idx.I.S.graph.n =
    Assn.list (dst + x.idx.I.S.graph.n + x.idx.I.S.graph.m)
      (List.replicate x.idx.I.S.graph.n 0) from rfl)
  sep_step from (⟨x.idx.asgEnc, partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 0,
    x.idx.Z₂l.length, List.replicate x.idx.I.S.graph.n 0⟩ : L107MarkSliceInput)
  have hz := x.z2_slice
  rw [hz, x.z2_mask]
  have hV : l108Or3W (encParts x.idx.d.parts) (partStart x.idx.d.parts 2)
      (partStart x.idx.d.parts (2 + g * (10 + x.idx.m)))
      (partStart x.idx.d.parts (2 + g * (10 + (3 * x.idx.I.n + 2) + x.idx.m)))
      x.idx.I.S.graph.n = setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m) := x.regV_mask g hg
  have hE : l108Or3W (encParts x.idx.d.parts) (partStart x.idx.d.parts 3)
      (partStart x.idx.d.parts (3 + g * (9 + 2 * (3 * x.idx.I.n + 2) + x.idx.m)))
      (partStart x.idx.d.parts (3 + g * (9 + 3 * (3 * x.idx.I.n + 2) + x.idx.m)))
      x.idx.I.S.graph.m = setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m) := x.regE_mask g hg
  rw [hV, hE]
  sep_run

end

end MinorDecomp
