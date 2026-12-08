module

public import MinorDecomp.Nest.L107ChildMasks
import WordRAM.Sep.Tactic
import WordRAM.Sep.Bridge
import MinorDecomp.Wram.FastArithHook

/-!
# One opening of the planar children step

`l107ChildOpen` does the work of the children step at one opening `o`. It builds the masks of the
inner region and of the deletions (`l107ChildMasks`), copies the opening words of the assignment,
the cylinder of the input and the gap radial paths of `o` out of the lists of the step, and calls
the wrapper of the child cylinder core (`l107ChildCylWords`). The wrapper writes, at the start of
the free memory, the vertices and the edges of the vortex cell of `o`, the ends of the gap radial
paths, and the child cylinder, after a header (`l107RegionWords`). The rest of the free memory of
the call is left as a block that the caller does not read.

`l107ChildOpen_meets` proves the spec `l107ChildOpenSpec` when the wrapper meets its spec.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

@[expose] public section

/-- The work of the children step at opening `o`: the masks, the copies, and the call of the
wrapper of the core, in the free memory at `sc`. It returns the end of the memory it used. -/
wram_def l107ChildOpen (masksP copyP wrapP : ℕ) (o, n, m, inP, drP, asgP, nV, nE, sc) {
  cS := mem[inP + 1]
  cE := mem[inP + 2]
  cylLen := cE - cS
  gS := mem[inP + 6 + o]
  gE := mem[inP + 7 + o]
  nG := gE - gS
  sS := mem[drP + 12 + o]
  sE := mem[drP + 13 + o]
  sphLen := sE - sS
  space := 200 * (n + 1) * (cylLen + sphLen + nG + 1)
  mk := sc + space
  t := masksP(m, n, drP, asgP, nV, nE, mk)
  sideP := mk + nV + nE + nV
  aS := mem[asgP + 2]
  t := copyP(asgP, aS, sideP, 0, nV)
  cylP := sideP + nV
  t := copyP(inP, cS, cylP, 0, cylLen)
  gapP := cylP + cylLen
  t := copyP(inP, gS, gapP, 0, nG)
  r := wrapP(n, m, o, 2, 1, cylP, cylLen, gapP, nG, drP, mk, mk + nV, mk + nV + nE, sideP, sc)
  return gapP + nG
}

variable {D : ℕ → ℕ}

/-- The memory that `l107ChildOpen` uses at opening `o`: the memory of the core, the three masks,
the opening words, the cylinder, and the gap radial paths of `o`. -/
noncomputable def l107ChildOpenSize (x : L107ChildIn D) (o : Fin BandKind.planar.openings) : ℕ :=
  l107ChildCylCoreSpace x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) +
    (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n) + x.idx.I.S.graph.n +
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
    x.idx.I.nG o

/-- The time of `l107ChildOpen` at opening `o`. -/
noncomputable def l107ChildOpenCost (x : L107ChildIn D) (o : Fin BandKind.planar.openings) : ℕ :=
  l107ChildCylWordsCost x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) +
    l107ChildMasksCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length +
    21 * (x.idx.I.S.graph.n +
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
      x.idx.I.nG o) + 400

/-- The words that `l107ChildOpen` writes at `sc` for opening `o` and the child `ch` of the
sphere of `o`. -/
noncomputable def l107ChildOpenWords (x : L107ChildIn D) (o : Fin BandKind.planar.openings)
    (sc : ℕ) (ch : L107CoreChData (x.core o)) : List ℕ :=
  l107RegionWords sc (l107CoreVList (x.core o)) (l107CoreEList (x.core o))
    (l107CoreRayEnds (x.core o)) (l107CoreChildCyl (x.core o) ch)

/-- **The spec of `l107ChildOpen`** at opening `o`.

* **Arguments:** `[o, n, m, inP, drP, asgP, |V(G)|, |E(G)|, sc]`.
* **Precondition:** the input at `inP`, the drawing at `drP`, the assignment at `asgP`, and
  `l107ChildOpenSize x o` free words at `sc`.
* **Postcondition:** the three lists are kept, and the words `l107ChildOpenWords` of the core for
  some child `ch` of the sphere of `o` are at `sc`, followed by a block. The words fit in the
  memory of the step. The value is the end of the memory used. -/
noncomputable def l107ChildOpenSpec (w : ℕ) (D : ℕ → ℕ) :
    Spec (L107ChildIn D × Fin BandKind.planar.openings) where
  pre := fun (x, o) args => ⨆ (inP : ℕ) (drP : ℕ) (asgP : ℕ) (sc : ℕ),
    ⌜args = [o.1, x.idx.I.n, x.idx.m, inP, drP, asgP, x.idx.I.S.graph.n, x.idx.I.S.graph.m,
        sc] ∧
      inP + x.idx.I.enc.length < 2 ^ w ∧ drP + x.idx.d.words.length < 2 ^ w ∧
      asgP + x.idx.asgEnc.length < 2 ^ w ∧ sc + l107ChildOpenSize x o < 2 ^ w⌝ *
    Assn.list inP x.idx.I.enc * Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.free sc (l107ChildOpenSize x o)
  post := fun (x, o) args v => ⨆ (inP : ℕ) (drP : ℕ) (asgP : ℕ) (sc : ℕ)
      (ch : L107CoreChData (x.core o)),
    ⌜args = [o.1, x.idx.I.n, x.idx.m, inP, drP, asgP, x.idx.I.S.graph.n, x.idx.I.S.graph.m,
        sc] ∧ (l107ChildOpenWords x o sc ch).length ≤ l107ChildOpenSize x o ∧
      v = sc + l107ChildOpenSize x o⌝ *
    Assn.list inP x.idx.I.enc * Assn.list drP x.idx.d.words * Assn.list asgP x.idx.asgEnc *
    Assn.list sc (l107ChildOpenWords x o sc ch) *
    Assn.block (sc + (l107ChildOpenWords x o sc ch).length)
      (l107ChildOpenSize x o - (l107ChildOpenWords x o sc ch).length)

end

public section

variable {D : ℕ → ℕ}

/-- The spec of the wrapper of the core (`l107ChildCylWordsSpec`) at the input `x.core o`, with
the fields of the input read from `x`, and the words that the core writes joined into one list
(`l107ChildOpenWords`). -/
private noncomputable def wrapSpec (w : ℕ) (D : ℕ → ℕ) :
    Spec (L107ChildIn D × Fin BandKind.planar.openings) where
  pre := fun (x, o) args =>
    let cylEnc := encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P
    let space := l107ChildCylCoreSpace x.idx.I.n cylEnc.length (x.idx.d.sph o).words.length
      (x.idx.I.nG o)
    ⨆ (cylP : ℕ) (gapP : ℕ) (drP : ℕ) (regVP : ℕ) (regEP : ℕ) (z2P : ℕ) (sideP : ℕ) (hp : ℕ),
      ⌜args = [x.idx.I.n, x.idx.m, o.1, 2, 1, cylP, cylEnc.length, gapP, x.idx.I.nG o, drP,
          regVP, regEP, z2P, sideP, hp] ∧
        x.idx.I.S.graph.IsValid ∧ cylP + cylEnc.length < 2 ^ w ∧
        drP + x.idx.d.words.length < 2 ^ w ∧ regVP + x.idx.I.S.graph.n < 2 ^ w ∧
        regEP + x.idx.I.S.graph.m < 2 ^ w ∧ z2P + x.idx.I.S.graph.n < 2 ^ w ∧
        sideP + x.idx.I.S.graph.n < 2 ^ w ∧ gapP + x.idx.I.nG o < 2 ^ w ∧
        hp + space < 2 ^ w⌝ *
      Assn.list cylP cylEnc * Assn.list drP x.idx.d.words *
      Assn.list regVP (setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)) *
      Assn.list regEP (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)) *
      Assn.list z2P (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)) *
      Assn.list sideP (sideWords x.idx.I.S.graph.n x.idx.side) *
      Assn.list gapP (List.ofFn fun k => (x.idx.I.gap o k).1) *
      Assn.free hp space *
      $ (l107ChildCylWordsCost x.idx.I.n cylEnc.length (x.idx.d.sph o).words.length
          (x.idx.I.nG o) : ℤ)
  post := fun (x, o) args ret =>
    let cylEnc := encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P
    let space := l107ChildCylCoreSpace x.idx.I.n cylEnc.length (x.idx.d.sph o).words.length
      (x.idx.I.nG o)
    ⨆ (cylP : ℕ) (gapP : ℕ) (drP : ℕ) (regVP : ℕ) (regEP : ℕ) (z2P : ℕ) (sideP : ℕ) (hp : ℕ)
      (ch : L107CoreChData (x.core o)),
      ⌜args = [x.idx.I.n, x.idx.m, o.1, 2, 1, cylP, cylEnc.length, gapP, x.idx.I.nG o, drP,
          regVP, regEP, z2P, sideP, hp] ∧
        (l107ChildOpenWords x o hp ch).length ≤ space ∧
        ret = hp + (l107ChildOpenWords x o hp ch).length⌝ *
      Assn.list cylP cylEnc * Assn.list drP x.idx.d.words *
      Assn.list regVP (setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)) *
      Assn.list regEP (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)) *
      Assn.list z2P (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)) *
      Assn.list sideP (sideWords x.idx.I.S.graph.n x.idx.side) *
      Assn.list gapP (List.ofFn fun k => (x.idx.I.gap o k).1) *
      Assn.list hp (l107ChildOpenWords x o hp ch) *
      Assn.block (hp + (l107ChildOpenWords x o hp ch).length)
        (space - (l107ChildOpenWords x o hp ch).length)

/-- The wrapper meets `wrapSpec`: this is its spec at `x.core o`, with the four lists that the
core writes after the header joined to the header (`l107RegionWords_join`). -/
private theorem wrap_meets {w : ℕ} {p : Program} {wrapP : ℕ}
    (hW : Meets w p wrapP (l107ChildCylWordsSpec w)) : Meets w p wrapP (wrapSpec w D) := by
  refine Meets.weaken hW fun ⟨x, o⟩ args _ _ _ _ hpre => ⟨x.core o, hpre, fun v => ?_⟩
  refine le_trans ?_ (Assn.le_mul_gc _)
  dsimp only [l107ChildCylWordsSpec, wrapSpec]
  refine iSup_le fun cylP => iSup_le fun gapP => iSup_le fun drP => iSup_le fun regVP =>
    iSup_le fun regEP => iSup_le fun z2P => iSup_le fun sideP => iSup_le fun hp =>
    iSup_le fun ch => ?_
  refine le_iSup_of_le cylP (le_iSup_of_le gapP (le_iSup_of_le drP (le_iSup_of_le regVP
    (le_iSup_of_le regEP (le_iSup_of_le z2P (le_iSup_of_le sideP (le_iSup_of_le hp
    (le_iSup_of_le ch (le_of_eq ?_)))))))))
  have hre : (l107CoreRayEnds (x.core o)).length = x.idx.I.nG o := List.length_ofFn
  rw [show l107ChildOpenWords x o hp ch = l107RegionWords hp (l107CoreVList (x.core o))
      (l107CoreEList (x.core o)) (l107CoreRayEnds (x.core o)) (l107CoreChildCyl (x.core o) ch)
      from rfl, l107RegionWords_length, ← l107RegionWords_join _ _ _ _ _ _ hre, hre]
  simp only [mul_assoc]
  rfl


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- `l107ChildOpen` meets its spec, when the wrapper of the core meets its spec. -/
theorem l107ChildOpen_meets {w : ℕ} {p : Program} {f masksP copyP wrapP : ℕ}
    (hp : p.procs[f]? = some (l107ChildOpen masksP copyP wrapP))
    (hM : Meets w p masksP ((l107ChildMasksSpec w D).withCost fun x _ =>
      l107ChildMasksCost x.idx.I.S.graph.n x.idx.I.S.graph.m x.idx.Z₂l.length))
    (hC : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hW : Meets w p wrapP (l107ChildCylWordsSpec w)) :
    Meets w p f ((l107ChildOpenSpec w D).withCost fun xo _ => l107ChildOpenCost xo.1 xo.2) := by
  sep_enter ⟨x, o⟩ with hin hdr hasg hsc
  dsimp only [l107ChildOpenCost] at *
  -- The facts about the three lists.
  have ho := o.2
  simp only [BandKind.openings] at ho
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
  have hal : x.idx.asgEnc.length = 4 + x.idx.Z₂l.length + x.idx.I.S.graph.n := by
    simp [PlanarChildrenIdx.asgEnc, encParts_length, sideWords]
    wr_omega
  have hcl := x.cyl_len
  have hgl := x.gap_len o
  have hsl := x.sph_len o
  have hcylfit : partStart x.idx.I.parts 0 +
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length ≤
      x.idx.I.enc.length :=
    partStart_add_le x.idx.I.parts (i := 0) (by wr_omega)
  have hgapfit : partStart x.idx.I.parts (5 + o.1) + x.idx.I.nG o ≤ x.idx.I.enc.length := by
    have := partStart_add_le x.idx.I.parts (i := 5 + o.1) (by wr_omega)
    rwa [x.in_getD_gap, List.length_ofFn] at this
  have hsidefit : partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1 +
      x.idx.I.S.graph.n ≤ x.idx.asgEnc.length := by
    have h := partStart_add_le [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] (i := 1)
      (by simp)
    have hl : ([x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side].getD 1 []).length =
        x.idx.I.S.graph.n := by simp [sideWords]
    rw [hl] at h
    exact h
  -- The free memory, cut into the five regions.
  have hsize : l107ChildOpenSize x o = l107ChildCylCoreSpace x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) +
      (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n) + x.idx.I.S.graph.n +
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
      x.idx.I.nG o := rfl
  sep_apply (show Assn.free sc (l107ChildOpenSize x o) = Assn.free sc (l107ChildCylCoreSpace
      x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) +
      (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n) + x.idx.I.S.graph.n +
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
      x.idx.I.nG o) from rfl)
  sep_apply (l107cm_free_split5 sc (l107ChildCylCoreSpace x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o))
    (x.idx.I.S.graph.n + x.idx.I.S.graph.m + x.idx.I.S.graph.n) x.idx.I.S.graph.n
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
    (x.idx.I.nG o))
  have hspace : l107ChildCylCoreSpace x.idx.I.n
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length
      (x.idx.d.sph o).words.length (x.idx.I.nG o) = 200 * (x.idx.I.n + 1) *
      ((encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
        (x.idx.d.sph o).words.length + x.idx.I.nG o + 1) := rfl
  have hsp1 : 200 * (x.idx.I.n + 1) ≤ 200 * (x.idx.I.n + 1) *
      ((encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
        (x.idx.d.sph o).words.length + x.idx.I.nG o + 1) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hsp2 :
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
        (x.idx.d.sph o).words.length + x.idx.I.nG o + 1 ≤ 200 * (x.idx.I.n + 1) *
      ((encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length +
        (x.idx.d.sph o).words.length + x.idx.I.nG o + 1) :=
    Nat.le_mul_of_pos_left _ (by wr_omega)
  -- The starts of the parts, read in the headers.
  sep_step
  obtain rfl : cS = partStart x.idx.I.parts 0 := by rw [hcS]; exact x.in_get (by wr_omega) rfl _
  sep_step
  obtain rfl : cE = partStart x.idx.I.parts 1 := by rw [hcE]; exact x.in_get (by wr_omega) rfl _
  sep_step
  rw [hcl] at hcylLen
  subst hcylLen
  sep_step
  obtain rfl : gS = partStart x.idx.I.parts (5 + o.1) := by
    rw [hgS]; exact x.in_get (by wr_omega) (by wr_omega) _
  sep_step
  obtain rfl : gE = partStart x.idx.I.parts (5 + o.1 + 1) := by
    rw [hgE]; exact x.in_get (by wr_omega) (by wr_omega) _
  sep_step
  rw [hgl] at hnG
  subst hnG
  sep_step
  obtain rfl : sS = partStart x.idx.d.parts (11 + o.1) := by
    rw [hsS]; exact x.dr_get (by wr_omega) (by wr_omega) _
  sep_step
  obtain rfl : sE = partStart x.idx.d.parts (11 + o.1 + 1) := by
    rw [hsE]; exact x.dr_get (by wr_omega) (by wr_omega) _
  sep_step
  rw [hsl] at hsphLen
  subst hsphLen
  sep_step
  rw [← hspace] at hspace_1
  subst hspace_1
  -- The masks.
  have hW' := wrap_meets (D := D) hW
  clear hW
  sep_step
  subst hmk
  sep_step from x
  -- The opening words of the assignment, the cylinder and the gap radial paths, copied.
  sep_step
  subst hsideP
  sep_step
  obtain rfl : aS = partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1 := by
    rw [haS]; exact x.asg_get (by wr_omega) rfl _
  sep_apply (show ∀ a, Assn.free a x.idx.I.S.graph.n =
    Assn.list a (List.replicate x.idx.I.S.graph.n 0) from fun _ => rfl)
  sep_step from (x.idx.asgEnc, List.replicate x.idx.I.S.graph.n 0,
    partStart [x.idx.Z₂l, sideWords x.idx.I.S.graph.n x.idx.side] 1, 0, x.idx.I.S.graph.n)
  rw [l107cm_copy_fresh, x.side_slice]
  sep_step
  subst hcylP
  sep_apply (show ∀ a, Assn.free a
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length =
    Assn.list a (List.replicate
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length 0)
    from fun _ => rfl)
  sep_step from (x.idx.I.enc, List.replicate
      (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length 0,
    partStart x.idx.I.parts 0, 0,
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P).length)
  rw [l107cm_copy_fresh, x.cyl_slice]
  sep_step
  subst hgapP
  sep_apply (show ∀ a, Assn.free a (x.idx.I.nG o) =
    Assn.list a (List.replicate (x.idx.I.nG o) 0) from fun _ => rfl)
  sep_step from (x.idx.I.enc, List.replicate (x.idx.I.nG o) 0, partStart x.idx.I.parts (5 + o.1),
    0, x.idx.I.nG o)
  rw [l107cm_copy_fresh, x.gap_slice o]
  -- The call of the wrapper.
  have hval := x.graph_valid
  sep_step from (x, o)
  -- The masks, the copies and the rest of the memory of the core, folded into one block.
  have hm1 : (setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)).length = x.idx.I.S.graph.n := by
    simp [setMask]
  have hm2 : (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)).length = x.idx.I.S.graph.m := by
    simp [setMask]
  have hm3 : (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)).length =
      x.idx.I.S.graph.n := by
    simp [setMask]
  have hsw : (sideWords x.idx.I.S.graph.n x.idx.side).length = x.idx.I.S.graph.n := by
    simp [sideWords]
  have hgo : (List.ofFn fun k => (x.idx.I.gap o k).1).length = x.idx.I.nG o := List.length_ofFn
  sep_apply (l107cm_block_list (setMask x.idx.I.S.graph.n (x.idx.d.regV x.idx.m)))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (setMask x.idx.I.S.graph.m (x.idx.d.regE x.idx.m)))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (setMask x.idx.I.S.graph.n (x.idx.Z₂l.toFinset : Set ℕ)))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (sideWords x.idx.I.S.graph.n x.idx.side))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list
    (encodeCylinder x.idx.I.T x.idx.I.hR x.idx.I.arcChoice x.idx.I.hN x.idx.I.P))
  on_goal 2 => wr_omega
  sep_apply (l107cm_block_list (List.ofFn fun k => (x.idx.I.gap o k).1))
  on_goal 2 => wr_omega
  sep_run


end

end MinorDecomp
