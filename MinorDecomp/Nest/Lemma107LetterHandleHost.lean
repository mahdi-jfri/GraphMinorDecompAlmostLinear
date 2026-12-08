module

public import MinorDecomp.Nest.Lemma107LetterHost
import MinorDecomp.Wram.FastArithHook

/-!
# The host of a handle (statement)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) draws a handle `ABA^RB^R` from two planar
families. Each family gives a strip and a rectangle, and around `Ω_g` we meet the
`X` boundary of `A`, the `X` boundary of `B`, the `Y` boundary of `A` backwards and the `Y` boundary
of `B` backwards, with a gap after each. The ordinary part is a torus minus a disk.

As for a crosscap (`Nest/Lemma107LetterHost.lean`), the host is the part of the band outside
`D_{3n+2}`. Here we state it for a handle (`LetterHandleHostStatement`), so that its proof can be
given apart from the rest. The data are those of the crosscap with two rectangles.

* The refined annulus `Ma` and the two refined rectangles `MA` and `MB`, as `LetterSource`s.
* The eight chords of level `3n + 2`. The chords `W1`, …, `W4` lie in the annulus, and `Wk` cuts
  off the piece around the gap `Gk`. The chords `SA1`, `SA2` lie in the rectangle of `A`, on the
  paths `3n + 4` and `5n - 5`, and `SB1`, `SB2` likewise in the rectangle of `B`.
* The cycle of the eight pieces (`LetterChordRing 8`). Around the opening we meet the pieces of
  `W1`, `SB1`, `W4`, `SA1`, `W3`, `SB2`, `W2`, `SA2`, in this order.
* The traced sphere `sph` built on the child sphere of the cycle.

The conclusion is a `LetterHost` for the handle.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The eight chords of a handle -/

/-- The pattern of the eight pieces of a handle: the pieces at even places come from the annulus,
those at places `1` and `5` from the rectangle of `B`, and those at places `3` and `7` from the
rectangle of `A`. -/
def letterHandle8 {α : Type*} (a rA rB : α) : Fin 8 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => rB
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => rA
  | ⟨4, _⟩ => a
  | ⟨5, _⟩ => rB
  | ⟨6, _⟩ => a
  | ⟨7, _⟩ => rA

/-- The faces of the eight pieces: the hole of the annulus, or the cap of a rectangle. -/
def letterHandleF {Ma MA MB : NodeMap} (fa : Fin Ma.F) (fA : Fin MA.F) (fB : Fin MB.F) :
    (i : Fin 8) → Fin (letterHandle8 Ma MA MB i).F
  | ⟨0, _⟩ => fa
  | ⟨1, _⟩ => fB
  | ⟨2, _⟩ => fa
  | ⟨3, _⟩ => fA
  | ⟨4, _⟩ => fa
  | ⟨5, _⟩ => fB
  | ⟨6, _⟩ => fa
  | ⟨7, _⟩ => fA

/-- The chords of the eight pieces, in the order `W1, SB1, W4, SA1, W3, SB2, W2, SA2` around the
cycle. -/
def letterHandleCh {Ma MA MB : NodeMap} {fa : Fin Ma.F} {fA : Fin MA.F} {fB : Fin MB.F}
    {Ωa ΩA ΩB : List ℕ} (W1 : LetterChord Ma fa Ωa) (SB1 : LetterChord MB fB ΩB)
    (W4 : LetterChord Ma fa Ωa) (SA1 : LetterChord MA fA ΩA) (W3 : LetterChord Ma fa Ωa)
    (SB2 : LetterChord MB fB ΩB) (W2 : LetterChord Ma fa Ωa) (SA2 : LetterChord MA fA ΩA) :
    (i : Fin 8) → LetterChord (letterHandle8 Ma MA MB i) (letterHandleF fa fA fB i)
      (letterHandle8 Ωa ΩA ΩB i)
  | ⟨0, _⟩ => W1
  | ⟨1, _⟩ => SB1
  | ⟨2, _⟩ => W4
  | ⟨3, _⟩ => SA1
  | ⟨4, _⟩ => W3
  | ⟨5, _⟩ => SB2
  | ⟨6, _⟩ => W2
  | ⟨7, _⟩ => SA2

/-- The refinements of the cells of the eight pieces. -/
def letterHandleRefs {Ma MA MB : NodeMap} {ca cA cB : List Cell}
    (ra : ∀ t : Fin ca.length, CellRefinement Ma ca[t])
    (rA : ∀ t : Fin cA.length, CellRefinement MA cA[t])
    (rB : ∀ t : Fin cB.length, CellRefinement MB cB[t]) :
    (i : Fin 8) → (t : Fin (letterHandle8 ca cA cB i).length) →
      CellRefinement (letterHandle8 Ma MA MB i) (letterHandle8 ca cA cB i)[t]
  | ⟨0, _⟩ => ra
  | ⟨1, _⟩ => rB
  | ⟨2, _⟩ => ra
  | ⟨3, _⟩ => rA
  | ⟨4, _⟩ => ra
  | ⟨5, _⟩ => rB
  | ⟨6, _⟩ => ra
  | ⟨7, _⟩ => rA

/-- **The outside of the child sphere of a handle.** Around the outside face of the cycle we meet
the eight chords in the order of the cycle: each chord `Wk` from its end to its start, and each
chord of a rectangle from its start to its end. As for a crosscap (`letterCrossFt`), two chords
that meet on a boundary may end at different nodes, and between them the outside runs along the
boundary (`letterSeg`). Each chord gives all its nodes but the last, which is the first node of the
next part. -/
def letterHandleFt {Ma MA MB : NodeMap} {fa : Fin Ma.F} {fA : Fin MA.F} {fB : Fin MB.F}
    {Ωa ΩA ΩB : List ℕ} (W1 : LetterChord Ma fa Ωa) (SB1 : LetterChord MB fB ΩB)
    (W4 : LetterChord Ma fa Ωa) (SA1 : LetterChord MA fA ΩA) (W3 : LetterChord Ma fa Ωa)
    (SB2 : LetterChord MB fB ΩB) (W2 : LetterChord Ma fa Ωa) (SA2 : LetterChord MA fA ΩA)
    (XbA YbA XbB YbB : List ℕ) : List ℕ :=
  W1.nds.reverse.dropLast ++ letterSeg XbB W1.startLab SB1.startLab ++
    SB1.nds.dropLast ++ letterSeg YbB SB1.endLab W4.endLab ++
    W4.nds.reverse.dropLast ++ letterSeg XbA W4.startLab SA1.startLab ++
    SA1.nds.dropLast ++ letterSeg YbA SA1.endLab W3.endLab ++
    W3.nds.reverse.dropLast ++ letterSeg YbB W3.startLab SB2.startLab ++
    SB2.nds.dropLast ++ letterSeg XbB SB2.endLab W2.endLab ++
    W2.nds.reverse.dropLast ++ letterSeg YbA W2.startLab SA2.startLab ++
    SA2.nds.dropLast ++ letterSeg XbA SA2.endLab W1.endLab

/-! ## The host -/

/-- **The data of the host of a handle**.

* `Ma`: the refined annulus outside `C_g`, with its hole `fa` labelled by `Ω_g` (`Ωa`) and its
  outer face `fsite` around the society vertices. No cell is drawn in either face.
* `MA`, `MB`: the refined rectangles of the two families, with their caps `fA`, `fB` labelled by
  their boundaries (`ΩA`, `ΩB`). No cell is drawn in a cap.
* The boundaries: turned by `shift`, `Ω_g` reads `x1A, inXA, xRA`, the gap `G1`, `x1B, inXB, xRB`,
  the gap `G2`, `yRA, inYA, y1A`, the gap `G3`, `yRB, inYB, y1B`, the gap `G4`. The cap of `A` reads
  `x1A, inXA, xRA`, the long side `inRA`, `yRA, inYA, y1A`, the long side `inLA`, and likewise for
  `B`. So each boundary is read in the same direction on `Ω_g` and on its cap (both families are
  planar). The annulus meets each rectangle only on its boundaries, and the rectangles are disjoint.
* The chords of level `3n + 2`. `W1`, …, `W4` are chords of `fa`, `SA1`, `SA2` chords of `fA`,
  and `SB1`, `SB2` chords of `fB`. Each flag of a chord is the chord of a cell. The kept side of
  `Wk` holds the gap `Gk`, and the kept sides of `SA1` and `SA2` hold the long sides `inLA` and
  `inRA` (and likewise for `B`). So `W1` runs from the boundary `XB` to `XA`, `W2` from `YA` to
  `XB`, `W3` from `YB` to `YA`, `W4` from `XA` to `YB`, `SA1` from `XA` to `YA`, `SA2` from `YA` to
  `XA`, `SB1` from `XB` to `YB`, and `SB2` from `YB` to `XB`, all ends strictly inside the
  boundaries. Along each boundary the ends on the path `3n + 4` come before the ends on the path
  `5n - 5`. The chords of one source are disjoint, and the outer face is on the far side of each
  `Wk`.
* `X`: the cycle of the eight pieces `W1, SB1, W4, SA1, W3, SB2, W2, SA2` cut off by the chords,
  with the sources above. `sph` is the traced sphere on its child sphere: same map, opening,
  outside face, cells and refinements. The outside face reads `letterHandleFt`, in one of the two
  directions, and misses the top cycle.
* The graph: as for a crosscap (`LetterCrossHostInput`), with three sources. -/
structure LetterHandleHostInput (S : Society) {n : ℕ} (Z : Finset ℕ) (Vout Eout : Set ℕ)
    (sph : BandSphere S.graph n) where
  /-- The refined annulus. -/
  Ma : LetterSource S.graph
  /-- The hole of the annulus. -/
  fa : Fin Ma.M.F
  /-- The outer face of the annulus. -/
  fsite : Fin Ma.M.F
  /-- The labels of the hole, `Ω_g`. -/
  Ωa : List ℕ
  fa_simple : Ma.M.IsSimpleFace fa
  fa_labs : Ma.M.faceLabs fa = Ωa.map some
  fsite_sites : Ma.M.AppearsAround fsite S.sites
  fa_fsite : ¬ Ma.M.SameFace fa fsite
  Ma_off : Ma.CellsOff fa ∧ Ma.CellsOff fsite
  /-- The refined rectangle of `A`. -/
  MA : LetterSource S.graph
  /-- The cap of the rectangle of `A`. -/
  fA : Fin MA.M.F
  /-- The labels of the cap of `A`. -/
  ΩA : List ℕ
  fA_simple : MA.M.IsSimpleFace fA
  fA_labs : MA.M.faceLabs fA = ΩA.map some
  MA_off : MA.CellsOff fA
  /-- The refined rectangle of `B`. -/
  MB : LetterSource S.graph
  /-- The cap of the rectangle of `B`. -/
  fB : Fin MB.M.F
  /-- The labels of the cap of `B`. -/
  ΩB : List ℕ
  fB_simple : MB.M.IsSimpleFace fB
  fB_labs : MB.M.faceLabs fB = ΩB.map some
  MB_off : MB.CellsOff fB
  /-- The corners of the two rectangles. -/
  x1A : ℕ
  xRA : ℕ
  y1A : ℕ
  yRA : ℕ
  x1B : ℕ
  xRB : ℕ
  y1B : ℕ
  yRB : ℕ
  /-- The inner nodes of the boundaries, of the long sides and of the gaps. -/
  inXA : List ℕ
  inYA : List ℕ
  inRA : List ℕ
  inLA : List ℕ
  inXB : List ℕ
  inYB : List ℕ
  inRB : List ℕ
  inLB : List ℕ
  G1 : List ℕ
  G2 : List ℕ
  G3 : List ℕ
  G4 : List ℕ
  shift : ℕ
  Ωa_eq : Ωa.rotate shift = [x1A] ++ inXA ++ [xRA] ++ G1 ++ [x1B] ++ inXB ++ [xRB] ++ G2 ++
    [yRA] ++ inYA ++ [y1A] ++ G3 ++ [yRB] ++ inYB ++ [y1B] ++ G4
  ΩA_eq : ΩA = [x1A] ++ inXA ++ [xRA] ++ inRA ++ [yRA] ++ inYA ++ [y1A] ++ inLA
  ΩB_eq : ΩB = [x1B] ++ inXB ++ [xRB] ++ inRB ++ [yRB] ++ inYB ++ [y1B] ++ inLB
  Ωa_nd : Ωa.Nodup
  ΩA_nd : ΩA.Nodup
  ΩB_nd : ΩB.Nodup
  /-- The annulus meets each rectangle only on its boundaries, and the rectangles are disjoint. -/
  shared_A : ∀ v, Ma.HasVert v → MA.HasVert v →
    v ∈ [x1A] ++ inXA ++ [xRA] ++ [yRA] ++ inYA ++ [y1A]
  shared_B : ∀ v, Ma.HasVert v → MB.HasVert v →
    v ∈ [x1B] ++ inXB ++ [xRB] ++ [yRB] ++ inYB ++ [y1B]
  shared_AB : ∀ v, MA.HasVert v → ¬ MB.HasVert v
  shared_edges : ∀ c ∈ Ma.cells, ∀ c' ∈ MA.cells ++ MB.cells, ∀ e ∈ c.edges, e ∉ c'.edges
  shared_edges_AB : ∀ c ∈ MA.cells, ∀ c' ∈ MB.cells, ∀ e ∈ c.edges, e ∉ c'.edges
  /-- The chords of level `3n + 2`. -/
  W1 : LetterChord Ma.M fa Ωa
  W2 : LetterChord Ma.M fa Ωa
  W3 : LetterChord Ma.M fa Ωa
  W4 : LetterChord Ma.M fa Ωa
  SA1 : LetterChord MA.M fA ΩA
  SA2 : LetterChord MA.M fA ΩA
  SB1 : LetterChord MB.M fB ΩB
  SB2 : LetterChord MB.M fB ΩB
  W_cells : W1.OnCells Ma.refs ∧ W2.OnCells Ma.refs ∧ W3.OnCells Ma.refs ∧ W4.OnCells Ma.refs
  S_cells : SA1.OnCells MA.refs ∧ SA2.OnCells MA.refs ∧ SB1.OnCells MB.refs ∧
    SB2.OnCells MB.refs
  W1_ends : W1.startLab ∈ inXB ∧ W1.endLab ∈ inXA
  W2_ends : W2.startLab ∈ inYA ∧ W2.endLab ∈ inXB
  W3_ends : W3.startLab ∈ inYB ∧ W3.endLab ∈ inYA
  W4_ends : W4.startLab ∈ inXA ∧ W4.endLab ∈ inYB
  SA1_ends : SA1.startLab ∈ inXA ∧ SA1.endLab ∈ inYA
  SA2_ends : SA2.startLab ∈ inYA ∧ SA2.endLab ∈ inXA
  SB1_ends : SB1.startLab ∈ inXB ∧ SB1.endLab ∈ inYB
  SB2_ends : SB2.startLab ∈ inYB ∧ SB2.endLab ∈ inXB
  order_XA : max (inXA.idxOf W4.startLab) (inXA.idxOf SA1.startLab) <
    min (inXA.idxOf W1.endLab) (inXA.idxOf SA2.endLab)
  order_XB : max (inXB.idxOf W1.startLab) (inXB.idxOf SB1.startLab) <
    min (inXB.idxOf W2.endLab) (inXB.idxOf SB2.endLab)
  order_YA : max (inYA.idxOf W2.startLab) (inYA.idxOf SA2.startLab) <
    min (inYA.idxOf W3.endLab) (inYA.idxOf SA1.endLab)
  order_YB : max (inYB.idxOf W3.startLab) (inYB.idxOf SB2.startLab) <
    min (inYB.idxOf W4.endLab) (inYB.idxOf SB1.endLab)
  W_disj : [W1.nds, W2.nds, W3.nds, W4.nds].Pairwise fun P Q => ∀ v ∈ P, v ∉ Q
  SA_disj : ∀ v ∈ SA1.nds, v ∉ SA2.nds
  SB_disj : ∀ v ∈ SB1.nds, v ∉ SB2.nds
  far_W1 : ¬ onChosenSide Ma.M.toMap W1.C W1.side fsite
  far_W2 : ¬ onChosenSide Ma.M.toMap W2.C W2.side fsite
  far_W3 : ¬ onChosenSide Ma.M.toMap W3.C W3.side fsite
  far_W4 : ¬ onChosenSide Ma.M.toMap W4.C W4.side fsite
  /-- The cycle of the eight pieces. -/
  X : LetterChordRing 8
  X_Ms : X.Ms = letterHandle8 Ma.M MA.M MB.M
  X_Ω : X.Ω = letterHandle8 Ωa ΩA ΩB
  X_f : HEq X.f (letterHandleF fa fA fB)
  X_ch : HEq X.ch (letterHandleCh W1 SB1 W4 SA1 W3 SB2 W2 SA2)
  X_cs : X.cs = letterHandle8 Ma.cells MA.cells MB.cells
  X_refs : HEq X.refs (letterHandleRefs Ma.refs MA.refs MB.refs)
  /-- The traced sphere is built on the child sphere of the cycle. -/
  sph_M : sph.M = X.toRing.fin.A
  sph_fo : HEq sph.fOpen X.toRing.fo
  sph_ft : HEq sph.fOut X.toRing.ft
  sph_cells : sph.cells = X.cells
  sph_refs : HEq sph.refs X.cellRefs
  ft_labs : ∃ r,
    sph.M.faceLabs sph.fOut =
      ((letterHandleFt W1 SB1 W4 SA1 W3 SB2 W2 SA2 ([x1A] ++ inXA ++ [xRA])
        ([yRA] ++ inYA ++ [y1A]) ([x1B] ++ inXB ++ [xRB]) ([yRB] ++ inYB ++ [y1B])).rotate
          r).map some ∨
    sph.M.faceLabs sph.fOut =
      ((letterHandleFt W1 SB1 W4 SA1 W3 SB2 W2 SA2 ([x1A] ++ inXA ++ [xRA])
        ([yRA] ++ inYA ++ [y1A]) ([x1B] ++ inXB ++ [xRB]) ([yRB] ++ inYB ++ [y1B])).rotate
          r).reverse.map some
  ft_top : ∀ v ∈ letterHandleFt W1 SB1 W4 SA1 W3 SB2 W2 SA2 ([x1A] ++ inXA ++ [xRA])
      ([yRA] ++ inYA ++ [y1A]) ([x1B] ++ inXB ++ [xRB]) ([yRB] ++ inYB ++ [y1B]),
    v ∉ (sph.D (BandSphere.top n)).verts
  /-- The opening nodes. -/
  ports_src : ∀ v ∈ sph.ports, v ∈ [x1A, xRA, y1A, yRA, x1B, xRB, y1B, yRB] ++ G1 ++ G2 ++
    G3 ++ G4 ++ inRA ++ inLA ++ inRB ++ inLB
  ports_top : ∀ v ∈ sph.ports, v ∉ (sph.D (BandSphere.top n)).verts
  /-- The sources in the graph. -/
  src_Z : ∀ v, Ma.HasVert v ∨ MA.HasVert v ∨ MB.HasVert v → v ∉ Z
  src_Eout : ∀ c ∈ Ma.cells ++ MA.cells ++ MB.cells, ∀ e ∈ c.edges, e ∉ Eout
  Vout_src : ∀ v ∈ Vout, Ma.HasVert v ∨ MA.HasVert v ∨ MB.HasVert v → v ∈ sph.ports
  Vout_sph : ∀ v ∈ Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports
  cover_V : ∀ v, v < S.graph.n → v ∉ Z → v ∉ Vout → Ma.HasVert v ∨ MA.HasVert v ∨ MB.HasVert v
  cover_E : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
    (∃ c ∈ Ma.cells, e ∈ c.edges) ∨ (∃ c ∈ MA.cells, e ∈ c.edges) ∨ ∃ c ∈ MB.cells, e ∈ c.edges
  sites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ v ∉ sph.insideV (BandSphere.top n)

/-- **The host of a handle**, as a statement (Lemma 10.7). From the data of `LetterHandleHostInput`,
there is a host rendition on the torus with one vortex cell bounded by the top trace of `sph`.

Sketch of a proof. It follows the sketch of `LetterCrossHostStatement`.

1. *The near part.* Split the child sphere `sph.M` along the top trace and keep the side of
   `fOut`. Its sealing face reads the top trace and becomes the vortex cell. Its face `fOut`
   reads `letterHandleFt` (`ft_labs`).
2. *The far part of the annulus.* The chords `W1`, …, `W4`, with the middles of the four boundaries
   between their ends, form a cycle of `Ma`: the middle of `XA`, `W1` backwards, the middle of
   `XB`, `W2` backwards, the middle of `YA`, `W3` backwards, the middle of `YB`, `W4` backwards.
   Split `Ma` along it and keep the side of `fsite` (`far_W1`, …, `far_W4`).
3. *The middles of the rectangles.* Split `MA` along `SA1`, the middle of `XA`, `SA2` and the
   middle of `YA`, and keep the side away from the cap `fA`. Do the same for `MB`.
4. *The paste.* Use the handle skeleton `handleBandSkeleton_full` with the corners
   `c0, …, c7` at the seams of the cycle on `XA` (path `3n + 4`), `XA` (path `5n - 5`), `XB`
   (`3n + 4`), `XB` (`5n - 5`), `YA` (`5n - 5`), `YA` (`3n + 4`), `YB` (`5n - 5`) and `YB`
   (`3n + 4`). At each seam the corner is the end nearer to the middle of the boundary. Its
   boundaries are the middles of the boundaries. Its gaps `G1`, …, `G4` are the chords `W1`, …,
   `W4`, its sides `R1`, `L1` the chords `SA2`, `SA1`, and its sides `R2`, `L2` the chords `SB2`,
   `SB1`, each with the stretches of boundary at its two seams. Paste the far part of the annulus
   into `f_outer`, the middle of `A` into `f_rect₁`, the middle of `B` into `f_rect₂`, and the near
   part into `f_open`. The faces match by `Ωa_eq`, `ΩA_eq`, `ΩB_eq` and `ft_labs`: the outside face
   of the child sphere reads `f_open` backwards. The Euler characteristic is `0` and the map is
   orientable, as for the skeleton, since each pasted map is a sphere.
5. *The cells.* As for a crosscap: a source cell on the kept side of a chord is a cell of `sph`,
   a cell on a far side goes to the host, and a cell crossed by a chord is joined again across
   its chord by the paste. -/
def LetterHandleHostStatement : Prop :=
  ∀ (S : Society) (n : ℕ) (Z : Finset ℕ) (Vout Eout : Set ℕ) (sph : BandSphere S.graph n),
    LetterHandleHostInput S Z Vout Eout sph → Nonempty (LetterHost S Z Vout Eout sph .handle)

end

end MinorDecomp
