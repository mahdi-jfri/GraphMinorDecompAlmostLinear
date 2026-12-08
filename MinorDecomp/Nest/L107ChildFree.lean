module

public import MinorDecomp.Nest.L107ChildFreeFacts
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The free vertices and edges of the planar children step

`l107ChildFree` lists the vertices and the edges of the inner region that the assignment leaves
free (`BandSphereData.freeV`, `BandSphereData.freeE`). It builds the masks of the inner region
and of the deletions (`l107ChildMasks`), copies the opening words of the assignment and the ends
of the edges of the graph, and calls the procedures that list the vertices and the edges of a
vortex cell (`l107BuildHoleV`, `l107BuildHoleE`) with the opening word `0` and a mask of zeros in
place of the mask of the core (`L107ChildIn.freeV_iff`, `L107ChildIn.freeE_iff`). It writes the
two lengths, then the two lists, at the start of its free memory.

`l107ChildFree_meets` proves the spec `l107ChildFreeSpec`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The free vertices and edges, in the free memory at `sc`: two words for the two lengths, room
for the two lists, then the scratch. -/
wram_def l107ChildFree (masksP copyP holeVP holeEP : ℕ) (n, m, inP, drP, asgP, nV, nE, sc) {
  mk := sc + 2 + nV + nE
  t := masksP(m, n, drP, asgP, nV, nE, mk)
  sideP := mk + nV + nE + nV
  aS := mem[asgP + 2]
  t := copyP(asgP, aS, sideP, 0, nV)
  zP := sideP + nV
  iP := zP + nV
  lV := holeVP(nV, 0, mk, zP, mk + nV + nE, sideP, sc + 2, iP)
  mem[sc] := lV
  cS := mem[inP + 1]
  gW := mem[inP + cS + 2]
  gP := iP + nV
  t := copyP(inP, cS + gW + 2, gP, 0, nE + nE)
  zE := gP + nE + nE
  iE := zE + nE
  lE := holeEP(nE, 0, gP, mk + nV, zE, mk + nV + nE, sideP, sc + 2 + nV, iE)
  mem[sc + 1] := lE
  return 0
}

variable {D : ℕ → ℕ}

/-- The time of `l107ChildFree`. -/
def l107ChildFreeCost (nV nE z : ℕ) : ℕ :=
  l107ChildMasksCost nV nE z + 181 * nV + 242 * nE + 500

/-- **The spec of `l107ChildFree`.**

* **Arguments:** `[n, m, inP, drP, asgP, |V(G)|, |E(G)|, sc]`.
* **Precondition:** the input at `inP`, the drawing at `drP`, the assignment at `asgP`, and
  `l107ChildFreeSize |V(G)| |E(G)|` free words at `sc`.
* **Postcondition:** the three lists are kept. At `sc` are the lengths of the lists of the free
  vertices and of the free edges, at `sc + 2` the free vertices, and at `sc + 2 + |V(G)|` the
  free edges. The rest of the memory is in blocks. -/
noncomputable def l107ChildFreeSpec (w : ℕ) (D : ℕ → ℕ) : Spec (L107ChildIn D) where
  pre := fun x args =>
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    ⨆ (inP : ℕ) (drP : ℕ) (asgP : ℕ) (sc : ℕ),
    ⌜args = [x.idx.I.n, x.idx.m, inP, drP, asgP, nV, nE, sc] ∧
      inP + x.idx.I.enc.length < 2 ^ w ∧ drP + x.idx.d.words.length < 2 ^ w ∧
      asgP + x.idx.asgEnc.length < 2 ^ w ∧ sc + l107ChildFreeSize nV nE < 2 ^ w⌝ *
    Assn.list inP x.idx.I.enc * Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.free sc (l107ChildFreeSize nV nE)
  post := fun x args v =>
    let nV := x.idx.I.S.graph.n
    let nE := x.idx.I.S.graph.m
    let vf := l107ChildSetList nV (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    let ef := l107ChildSetList nE (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side)
    ⨆ (inP : ℕ) (drP : ℕ) (asgP : ℕ) (sc : ℕ),
    ⌜args = [x.idx.I.n, x.idx.m, inP, drP, asgP, nV, nE, sc] ∧ v = 0⌝ *
    Assn.list inP x.idx.I.enc * Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.list sc [vf.length, ef.length] * Assn.list (sc + 2) vf *
    Assn.block (sc + 2 + vf.length) (nV - vf.length) *
    Assn.list (sc + 2 + nV) ef *
    Assn.block (sc + 2 + nV + ef.length) (nE - ef.length) *
    Assn.block (sc + 2 + nV + nE) (5 * nV + 5 * nE)

end

public section

variable {D : ℕ → ℕ}

set_option hygiene false in
/-- The number of vertices of the graph, in the proof below. -/
local notation "xnV" => x.idx.I.S.graph.n
set_option hygiene false in
/-- The number of edges of the graph, in the proof below. -/
local notation "xnE" => x.idx.I.S.graph.m
set_option hygiene false in
/-- The words of the cylinder of the input, in the proof below. -/
local notation "xCyl" =>
  (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P)
set_option hygiene false in
/-- The free vertices, in the proof below. -/
local notation "xVF" => (l107ChildSetList x.idx.I.S.graph.n
  (x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side))
set_option hygiene false in
/-- The free edges, in the proof below. -/
local notation "xEF" => (l107ChildSetList x.idx.I.S.graph.m
  (x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildFree` meets its spec. -/
theorem l107ChildFree_meets {w : ℕ} {p : Program} {f masksP copyP holeVP holeEP : ℕ}
    (hp : p.procs[f]? = some (l107ChildFree masksP copyP holeVP holeEP))
    (hM : Meets w p masksP ((l107ChildMasksSpec w D).withCost fun x _ =>
      l107ChildMasksCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length))
    (hC : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hV : Meets w p holeVP ((l107BuildHoleVSpec w).withCost fun s _ => l107BuildHoleVCost s.nV))
    (hE : Meets w p holeEP ((l107BuildHoleESpec w).withCost fun s _ => l107BuildHoleECost s.G.m)) :
    Meets w p f ((l107ChildFreeSpec w D).withCost fun x _ =>
      l107ChildFreeCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length) := by
  sep_enter x with hin hdr hasg hsc
  dsimp only [l107ChildFreeCost, l107BuildHoleVCost, l107BuildHoleECost] at *
  -- The facts about the three lists.
  have hpl := x.dr_parts_length
  have hipl := x.in_parts_length
  have hWl : x.idx.d.parts.length + 2 ≤ x.idx.d.words.length := by
    have := encParts_length x.idx.d.parts
    rw [show x.idx.d.words = encParts x.idx.d.parts from rfl, this]
    wr_omega
  have hIl : x.idx.I.parts.length + 2 ≤ x.idx.I.enc.length := by
    have := encParts_length x.idx.I.parts
    rw [show x.idx.I.enc = encParts x.idx.I.parts from rfl, this]
    wr_omega
  have hal : x.idx.asgEnc.length = 4 + x.idx.Z₂l.length + xnV := by
    simp [PlanarChildrenIdx.asgEnc, encParts_length, sideWords]
    wr_omega
  have hsidefit : partStart [x.idx.Z₂l, sideWords xnV x.idx.side] 1 + xnV ≤
      x.idx.asgEnc.length := by
    have h := partStart_add_le [x.idx.Z₂l, sideWords xnV x.idx.side] (i := 1) (by simp)
    have hl : ([x.idx.Z₂l, sideWords xnV x.idx.side].getD 1 []).length = xnV := by
      simp [sideWords]
    rw [hl] at h
    exact h
  have hcylfit : partStart x.idx.I.parts 0 + (xCyl).length ≤ x.idx.I.enc.length :=
    partStart_add_le x.idx.I.parts (i := 0) (by wr_omega)
  obtain ⟨hm1, hm2, -, -, -, -, hm7, hm8⟩ :=
    l107_cyl_meta_get x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P
  have hfm : (x.idx.I.S.graph.edges.flatMap fun p => [p.1, p.2]).length = 2 * xnE := by
    unfold Graph.m
    induction x.idx.I.S.graph.edges with | nil => simp | cons _ tl ih => simp [ih]; wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  -- The facts that the two list procedures need.
  have hb1 := l107cm_setMask_bit xnV (x.idx.d.regV x.idx.m)
  have hb2 := l107cm_setMask_bit xnE (x.idx.d.regE x.idx.m)
  have hb3 := l107cm_setMask_bit xnV (x.idx.Z₂l.toFinset : Set ℕ)
  have hb4 : ∀ v < xnV, (List.replicate xnV 0).getD v 0 = 0 ∨
      (List.replicate xnV 0).getD v 0 = 1 := fun v _ => Or.inl (l107cm_replicate_getD _ _)
  have hb5 : ∀ v < xnE, (List.replicate xnE 0).getD v 0 = 0 ∨
      (List.replicate xnE 0).getD v 0 = 1 := fun v _ => Or.inl (l107cm_replicate_getD _ _)
  have hl1 := Lemma107PlanarInput.setMask_length xnV (x.idx.d.regV x.idx.m)
  have hl2 := Lemma107PlanarInput.setMask_length xnE (x.idx.d.regE x.idx.m)
  have hl3 := Lemma107PlanarInput.setMask_length xnV (x.idx.Z₂l.toFinset : Set ℕ)
  have hl4 : (sideWords xnV x.idx.side).length = xnV := by simp [sideWords]
  have hfV := x.freeV_iff
  have hfE := x.freeE_iff
  have hends := x.regE_ends_lt
  -- The free memory, cut into its regions.
  have hsz : l107ChildFreeSize xnV xnE =
      2 + 6 * xnV + 6 * xnE := rfl
  sep_apply (l107cm_free_split10 sc xnV xnE)
  -- The masks.
  sep_step
  subst hmk
  sep_step from x
  -- The opening words of the assignment.
  sep_step
  subst hsideP
  sep_step
  obtain rfl : aS = partStart [x.idx.Z₂l, sideWords xnV x.idx.side] 1 := by
    rw [haS]; exact x.asg_get (by wr_omega) rfl _
  sep_apply (show Assn.free (sc + 2 + xnV + xnE + xnV + xnE + xnV) xnV =
    Assn.list (sc + 2 + xnV + xnE + xnV + xnE + xnV) (List.replicate xnV 0) from rfl)
  sep_step from (x.idx.asgEnc, List.replicate xnV 0,
    partStart [x.idx.Z₂l, sideWords xnV x.idx.side] 1, 0, xnV)
  rw [l107cm_copy_fresh, x.side_slice]
  -- The free vertices.
  sep_step
  subst hzP
  sep_step
  subst hiP
  sep_apply (show Assn.free (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV) xnV =
    Assn.list (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV) (List.replicate xnV 0)
    from rfl)
  sep_step from (⟨xnV, 0, setMask xnV (x.idx.d.regV x.idx.m), List.replicate xnV 0,
    setMask xnV (x.idx.Z₂l.toFinset : Set ℕ), sideWords xnV x.idx.side,
    x.idx.d.freeV x.idx.m x.idx.Z₂l.toFinset x.idx.side⟩ : L107HoleVInput)
  sep_apply (show Assn.free sc 2 = Assn.list sc [0, 0] from rfl)
  sep_step
  -- The ends of the edges of the graph.
  sep_step
  obtain rfl : cS = partStart x.idx.I.parts 0 := by rw [hcS]; exact x.in_get (by wr_omega) rfl _
  subst hlV
  sep_step
  have hg2 : x.idx.I.enc.getD (partStart x.idx.I.parts 0 + 2) 0 = (xCyl).getD 2 0 := by
    have h := encParts_getD_part x.idx.I.parts (i := 0) (j := 2) (by wr_omega)
      (by rw [x.in_getD_cyl]; wr_omega)
    rw [x.in_getD_cyl] at h
    exact h
  obtain rfl : gW = (xCyl).getD 2 0 := by
    rw [hgW, ← List.getD_eq_getElem _ 0]
    convert hg2 using 2
  have hgfit : partStart x.idx.I.parts 0 + ((xCyl).getD 2 0 + 2) + (xnE + xnE) ≤
      x.idx.I.enc.length := by wr_omega
  sep_step
  subst hgP
  sep_apply (show Assn.free (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV + xnV + xnV) (xnE + xnE) =
    Assn.list (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV + xnV + xnV)
      (List.replicate (xnE + xnE) 0) from rfl)
  sep_step from (x.idx.I.enc, List.replicate (xnE + xnE) 0,
    partStart x.idx.I.parts 0 + ((xCyl).getD 2 0 + 2), 0, xnE + xnE)
  have hge := x.gEdges_slice
  dsimp only at hge
  rw [l107cm_copy_fresh, hge]
  -- The free edges.
  sep_step
  subst hzE
  sep_step
  subst hiE
  sep_apply (show
    Assn.free (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV + xnV + xnV + xnE + xnE) xnE =
    Assn.list (sc + 2 + xnV + xnE + xnV + xnE + xnV + xnV + xnV + xnV + xnE + xnE)
      (List.replicate xnE 0) from rfl)
  sep_step from (⟨x.idx.I.S.graph, 0, setMask xnE (x.idx.d.regE x.idx.m), List.replicate xnE 0,
    setMask xnV (x.idx.Z₂l.toFinset : Set ℕ), sideWords xnV x.idx.side,
    x.idx.d.freeE x.idx.m x.idx.Z₂l.toFinset x.idx.side⟩ : L107HoleEInput)
  subst hlE
  sep_step
  -- The two lengths, and the rest of the memory in blocks.
  rw [show ([0, 0].set 0 (xVF).length).set 1 (xEF).length = [(xVF).length, (xEF).length] from rfl]
  have hi1 : (l107ChildInvTable xnV xVF).length = xnV := List.length_ofFn
  have hr1 : (List.replicate xnV 0).length = xnV := List.length_replicate
  have hr2 : (List.replicate xnE 0).length = xnE := List.length_replicate
  have hi2 : (l107ChildInvTable xnE xEF).length = xnE := List.length_ofFn
  sep_apply (Assn.free_le_block (sc + 2 + (xVF).length) (xnV - (xVF).length))
  sep_apply (Assn.free_le_block (sc + 2 + xnV + (xEF).length) (xnE - (xEF).length))
  sep_apply (Assn.list_le_block (a := sc + 2 + xnV + xnE)
    (l := setMask xnV (x.idx.d.regV x.idx.m)) rfl)
  sep_apply (l107cm_block_list (setMask xnE (x.idx.d.regE x.idx.m)))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (setMask xnV (x.idx.Z₂l.toFinset : Set ℕ)))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (sideWords xnV x.idx.side))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (List.replicate xnV 0))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (l107ChildInvTable xnV xVF))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (x.idx.I.S.graph.edges.flatMap fun p => [p.1, p.2]))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (List.replicate xnE 0))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (l107ChildInvTable xnE xEF))
  on_goal 2 => wr_omega
  sep_run

end

end MinorDecomp
