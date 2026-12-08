module

public import MinorDecomp.Nest.Lemma107LetterOfChords
public import MinorDecomp.Nest.Lemma107BandData
import MinorDecomp.Wram.FastArithHook

/-!
# The host of one letter (statement)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026) returns the ordinary part of the surface of
the band. For a crosscap this is the annulus outside `C_g` with the rectangle
glued in, a projective plane minus a disk, with every outside cell of `C_g` and
every rectangle cell. The child cylinder is then cut off along `D_{3n+2}`, with the cells read from
the sides of the traced cycles. What is left is the host: a rendition on the surface of the letter,
with one vortex cell bounded by `D_{3n+2}`. `BandSphereData` asks for it in its fields
`host`, `hole`, `host_rend`, and so on.

This file only states the host part for a crosscap (`LetterCrossHostStatement`). It is proved in a
separate file. The statement takes the data that the letter pipeline has when it needs the host.

* The refined annulus and the refined rectangle, as two spheres with their cells
  (`LetterSource`). The two boundaries of the rectangle lie on the hole of the annulus: the `X`
  boundary in the same direction, the `Y` boundary backwards (the crosscap twist).
* The four chords of level `3n + 2`, one level beyond `D_{3n+2}`: `W1` and `W2` in the annulus
  (each made of two radial parts and an arc of a cycle), `S1` and `S2` in the rectangle (two path
  middles).
* The cycle of the four pieces cut off by these chords (`LetterChordRing`), and the traced sphere
  `sph` built on its child sphere.

The conclusion (`LetterHost`) holds the host fields of `BandSphereData` for one opening.

We cut one level beyond `D_{3n+2}` because near the boundaries a level cycle may run along `C_g`
(the mixed radial paths). So `D_{3n+2}` is not one chord of the hole of the annulus, and the annulus
minus the pieces of level `3n + 1` would leave pockets near the boundaries. The chords of level
`3n + 2` are clean chords. Between `D_{3n+2}` and them, the host takes its part from the child
sphere.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The source spheres -/

/-- **A source sphere** of the letter pipeline: the refined annulus, or the refined rectangle with
its cap. It is a valid sphere whose labels are vertices of `G`, with the cells of `G` drawn in it
and their refinements. The conditions on the cells are those of `BandSphere`. -/
structure LetterSource (G : Graph) where
  /-- The map of the sphere. -/
  M : NodeMap
  valid : M.IsValid
  sphere : M.eulerChar = 2
  nodes_lt : ∀ v, M.IsNode v → v < G.n
  /-- The cells of `G` drawn in `M`. -/
  cells : List Cell
  /-- The refinement of each cell. -/
  refs : ∀ k : Fin cells.length, CellRefinement M cells[k]
  cell_ord : ∀ c ∈ cells, c.ports.length ≤ 3
  cell_nd : ∀ c ∈ cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧ ∀ v ∈ c.verts, v < G.n
  cell_faces : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ¬ M.SameFace (refs k₁).faceA (refs k₂).faceA ∧ ¬ M.SameFace (refs k₁).faceA (refs k₂).faceB ∧
    ¬ M.SameFace (refs k₁).faceB (refs k₂).faceA ∧ ¬ M.SameFace (refs k₁).faceB (refs k₂).faceB
  cell_chords : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ a ∈ cells[k₁].ports, ∀ b ∈ cells[k₁].ports, a ≠ b →
    ∀ a' ∈ cells[k₂].ports, ∀ b' ∈ cells[k₂].ports, a' ≠ b' →
      ¬ M.SameEdge ((refs k₁).chord a b) ((refs k₂).chord a' b')
  cell_edges : ∀ c ∈ cells, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  cell_edisj : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ e, e ∈ cells[k₁].edges → e ∉ cells[k₂].edges
  cell_np : ∀ c ∈ cells, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports
  cell_sh : ∀ k₁ k₂ : Fin cells.length, k₁ ≠ k₂ →
    ∀ v ∈ cells[k₁].verts, v ∈ cells[k₂].verts → M.IsNode v

namespace LetterSource

variable {G : Graph} (X : LetterSource G)

/-- No cell is drawn in the face `f`: the faces of each cell, and the far sides of its chords, are
not `f`. -/
def CellsOff (f : Fin X.M.F) : Prop :=
  ∀ k : Fin X.cells.length,
    ¬ X.M.SameFace (X.refs k).faceA f ∧ ¬ X.M.SameFace (X.refs k).faceB f ∧
    ∀ a ∈ X.cells[k].ports, ∀ b ∈ X.cells[k].ports, a ≠ b →
      ¬ X.M.SameFace f (X.M.t2 ((X.refs k).chord a b))

/-- A vertex of the source: a node of its map, or a vertex of one of its cells. -/
def HasVert (v : ℕ) : Prop :=
  X.M.IsNode v ∨ ∃ c ∈ X.cells, v ∈ c.verts

end LetterSource

/-! ## The four chords of a crosscap -/

/-- The pattern `a, b, a, b` of the four pieces of a crosscap: pieces `0` and `2` come from the
annulus, pieces `1` and `3` from the rectangle. -/
def letterCross4 {α : Type*} (a b : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => a
  | ⟨3, _⟩ => b

/-- The faces of the four pieces: the hole of the annulus, then the cap of the rectangle. -/
def letterCrossF {Ma Mr : NodeMap} (fa : Fin Ma.F) (fr : Fin Mr.F) :
    (i : Fin 4) → Fin (letterCross4 Ma Mr i).F
  | ⟨0, _⟩ => fa
  | ⟨1, _⟩ => fr
  | ⟨2, _⟩ => fa
  | ⟨3, _⟩ => fr

/-- The chords of the four pieces, in the order `W1, S1, W2, S2` around the cycle. -/
def letterCrossCh {Ma Mr : NodeMap} {fa : Fin Ma.F} {fr : Fin Mr.F} {Ωa Ωr : List ℕ}
    (W1 : LetterChord Ma fa Ωa) (S1 : LetterChord Mr fr Ωr) (W2 : LetterChord Ma fa Ωa)
    (S2 : LetterChord Mr fr Ωr) :
    (i : Fin 4) → LetterChord (letterCross4 Ma Mr i) (letterCrossF fa fr i) (letterCross4 Ωa Ωr i)
  | ⟨0, _⟩ => W1
  | ⟨1, _⟩ => S1
  | ⟨2, _⟩ => W2
  | ⟨3, _⟩ => S2

/-- The refinements of the cells of the four pieces. -/
def letterCrossRefs {Ma Mr : NodeMap} {ca cr : List Cell}
    (ra : ∀ t : Fin ca.length, CellRefinement Ma ca[t])
    (rr : ∀ t : Fin cr.length, CellRefinement Mr cr[t]) :
    (i : Fin 4) → (t : Fin (letterCross4 ca cr i).length) →
      CellRefinement (letterCross4 Ma Mr i) (letterCross4 ca cr i)[t]
  | ⟨0, _⟩ => ra
  | ⟨1, _⟩ => rr
  | ⟨2, _⟩ => ra
  | ⟨3, _⟩ => rr

namespace LetterChord

variable {M : NodeMap} {f : Fin M.F} {Ω : List ℕ} (ch : LetterChord M f Ω)

/-- The label where the chord starts: corner `i₁` of the face, the first of its nodes. -/
def startLab : ℕ := Ω[ch.i₁]'ch.hi₁

/-- The label where the chord ends: corner `i₂` of the face, the last of its nodes. -/
def endLab : ℕ := Ω[ch.i₂]'ch.hi₂

/-- Each flag of the chord is the chord of a cell of `cs`. -/
def OnCells {cs : List Cell} (refs : ∀ t : Fin cs.length, CellRefinement M cs[t]) : Prop :=
  ∀ k : Fin ch.Φ.length, ∃ t : Fin cs.length, ∃ a ∈ cs[t].ports, ∃ b ∈ cs[t].ports,
    a ≠ b ∧ ch.Φ[k] = (refs t).chord a b

end LetterChord

/-- The labels of a boundary from `p` towards `q`: `p` included, `q` left out, in either direction.
It is empty when `p = q`. -/
def letterSeg (bank : List ℕ) (p q : ℕ) : List ℕ :=
  if bank.idxOf p ≤ bank.idxOf q then
    (bank.drop (bank.idxOf p)).take (bank.idxOf q - bank.idxOf p)
  else
    ((bank.drop (bank.idxOf q + 1)).take (bank.idxOf p - bank.idxOf q)).reverse

/-- **The outside of the child sphere of a crosscap.** Around the outside face of the cycle we meet
`W1` from its end to its start, then `S1` backwards, `W2`, and `S2`. Two chords that meet on a
boundary may end at different nodes: one chord stops at the first contact of a path with `C_g`, the
other at its restriction point. Between them the outside runs along the boundary (`letterSeg`). Each
chord gives all its nodes but the last, which is the first node of the next part. -/
def letterCrossFt {Ma Mr : NodeMap} {fa : Fin Ma.F} {fr : Fin Mr.F} {Ωa Ωr : List ℕ}
    (W1 : LetterChord Ma fa Ωa) (S1 : LetterChord Mr fr Ωr) (W2 : LetterChord Ma fa Ωa)
    (S2 : LetterChord Mr fr Ωr) (Xb Yb : List ℕ) : List ℕ :=
  W1.nds.reverse.dropLast ++ letterSeg Yb W1.startLab S1.endLab ++
    S1.nds.reverse.dropLast ++ letterSeg Xb S1.startLab W2.startLab ++
    W2.nds.dropLast ++ letterSeg Yb W2.endLab S2.startLab ++
    S2.nds.dropLast ++ letterSeg Xb S2.endLab W1.endLab

/-! ## The host -/

/-- **The host of one letter**, the host fields of `BandSphereData` for one opening. It is
a rendition `host` of the host graph (`bandHostV`, `bandHostE`) with boundary `S.sites`, on the
surface of the letter. It has one vortex cell `hole`, whose terminals and vertices are the nodes of
the top trace of `sph` in order, and which has no edges. Every other cell is ordinary. With one
opening, `hole` is injective and the vortex cells are disjoint for free, and we read the terminals
in the order of the trace (`rev = false`). -/
structure LetterHost (S : Society) {n : ℕ} (Z : Finset ℕ) (Vout Eout : Set ℕ)
    (sph : BandSphere S.graph n) (ℓ : SurfaceLetter) where
  /-- The host rendition. -/
  host : Rendition
  /-- The vortex cell. -/
  hole : Fin host.cells.length
  host_rend : host.IsBorderedRenditionOn S.graph (bandHostV S.graph Z Vout fun _ : Fin 1 => sph)
    (bandHostE S.graph Z Eout fun _ : Fin 1 => sph) S.sites
  host_euler : host.map.eulerChar = SurfaceWord.eulerChar [ℓ]
  host_orient : host.map.IsOrientable ↔ SurfaceWord.isOrientable [ℓ] = true
  host_ordinary : ∀ i : Fin host.cells.length, i ≠ hole → host.cells[i].IsOrdinary
  hole_ports : host.cells[hole].ports = sph.topList
  hole_verts : host.cells[hole].verts = host.cells[hole].ports
  hole_edges : host.cells[hole].edges = []

/-- **The data of the host of a crosscap**.

* `Ma`: the refined annulus outside `C_g`, with its hole `fa` labelled by `Ω_g` (`Ωa`) and its
  outer face `fsite` around the society vertices. No cell is drawn in either face.
* `Mr`: the refined rectangle, with its cap `fr` labelled by its boundary (`Ωr`). No cell is
  drawn in the cap.
* The boundaries: turned by `shift`, `Ω_g` reads `x1, inX, xR`, the first gap `G1`, `y1`, `inY`
  backwards, `yR`, the second gap `G2`. The cap reads `x1, inX, xR`, the long side `inR`, then
  `yR, inY, y1`, the long side `inL`. The annulus and the rectangle share only the boundaries.
* The chords of level `3n + 2`: `W1` and `W2` are chords of `fa`, `S1` and `S2` chords of `fr`.
  Each flag of a chord is the chord of a cell. `W1` runs from the `Y` boundary to the `X` boundary,
  `S1` from the `X` boundary to the `Y` boundary, `W2` from `X` to `Y`, `S2` from `Y` to `X`, all
  ends strictly inside the boundaries. Along each boundary the ends of `W2` and `S1` (the path
  `3n + 4`) come before the ends of `W1` and `S2` (the path `5n - 5`). The outer face is on the far
  side of `W1` and `W2`.
* `X`: the cycle of the four pieces `W1, S1, W2, S2` cut off by the chords, with the sources above.
  `sph` is the traced sphere on its child sphere: same map, opening, outside face, cells and
  refinements. The outside face reads `letterCrossFt`, in one of the two directions, and misses
  the top cycle.
* The graph: the sources miss `Z` and `Eout`, and meet `Vout` only at the opening nodes, which are
  the corners, the gaps and the long sides, and miss the top cycle. Every vertex and edge of
  `G - Z` outside the outstanding graph lies in a source. The society vertices are outside the
  outstanding graph and the top closed inside. -/
structure LetterCrossHostInput (S : Society) {n : ℕ} (Z : Finset ℕ) (Vout Eout : Set ℕ)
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
  /-- The refined rectangle. -/
  Mr : LetterSource S.graph
  /-- The cap of the rectangle. -/
  fr : Fin Mr.M.F
  /-- The labels of the cap. -/
  Ωr : List ℕ
  fr_simple : Mr.M.IsSimpleFace fr
  fr_labs : Mr.M.faceLabs fr = Ωr.map some
  Mr_off : Mr.CellsOff fr
  /-- The corners of the rectangle. -/
  x1 : ℕ
  xR : ℕ
  y1 : ℕ
  yR : ℕ
  /-- The inner nodes of the boundaries, of the long sides and of the gaps. -/
  inX : List ℕ
  inY : List ℕ
  inR : List ℕ
  inL : List ℕ
  G1 : List ℕ
  G2 : List ℕ
  shift : ℕ
  Ωa_eq : Ωa.rotate shift = [x1] ++ inX ++ [xR] ++ G1 ++ [y1] ++ inY.reverse ++ [yR] ++ G2
  Ωr_eq : Ωr = [x1] ++ inX ++ [xR] ++ inR ++ [yR] ++ inY ++ [y1] ++ inL
  Ωa_nd : Ωa.Nodup
  Ωr_nd : Ωr.Nodup
  /-- The annulus and the rectangle share only the boundaries. -/
  shared : ∀ v, Ma.HasVert v → Mr.HasVert v → v ∈ [x1] ++ inX ++ [xR] ++ [yR] ++ inY ++ [y1]
  shared_edges : ∀ c ∈ Ma.cells, ∀ c' ∈ Mr.cells, ∀ e ∈ c.edges, e ∉ c'.edges
  /-- The chords of level `3n + 2`. -/
  W1 : LetterChord Ma.M fa Ωa
  S1 : LetterChord Mr.M fr Ωr
  W2 : LetterChord Ma.M fa Ωa
  S2 : LetterChord Mr.M fr Ωr
  W1_cells : W1.OnCells Ma.refs
  S1_cells : S1.OnCells Mr.refs
  W2_cells : W2.OnCells Ma.refs
  S2_cells : S2.OnCells Mr.refs
  W1_ends : W1.startLab ∈ inY ∧ W1.endLab ∈ inX
  S1_ends : S1.startLab ∈ inX ∧ S1.endLab ∈ inY
  W2_ends : W2.startLab ∈ inX ∧ W2.endLab ∈ inY
  S2_ends : S2.startLab ∈ inY ∧ S2.endLab ∈ inX
  order_X : max (inX.idxOf W2.startLab) (inX.idxOf S1.startLab) <
    min (inX.idxOf W1.endLab) (inX.idxOf S2.endLab)
  order_Y : max (inY.idxOf W2.endLab) (inY.idxOf S2.startLab) <
    min (inY.idxOf W1.startLab) (inY.idxOf S1.endLab)
  W_disj : ∀ v ∈ W1.nds, v ∉ W2.nds
  S_disj : ∀ v ∈ S1.nds, v ∉ S2.nds
  far_W1 : ¬ onChosenSide Ma.M.toMap W1.C W1.side fsite
  far_W2 : ¬ onChosenSide Ma.M.toMap W2.C W2.side fsite
  /-- The cycle of the four pieces. -/
  X : LetterChordRing 4
  X_Ms : X.Ms = letterCross4 Ma.M Mr.M
  X_Ω : X.Ω = letterCross4 Ωa Ωr
  X_f : HEq X.f (letterCrossF fa fr)
  X_ch : HEq X.ch (letterCrossCh W1 S1 W2 S2)
  X_cs : X.cs = letterCross4 Ma.cells Mr.cells
  X_refs : HEq X.refs (letterCrossRefs Ma.refs Mr.refs)
  /-- The traced sphere is built on the child sphere of the cycle. -/
  sph_M : sph.M = X.toRing.fin.A
  sph_fo : HEq sph.fOpen X.toRing.fo
  sph_ft : HEq sph.fOut X.toRing.ft
  sph_cells : sph.cells = X.cells
  sph_refs : HEq sph.refs X.cellRefs
  ft_labs : ∃ r,
    sph.M.faceLabs sph.fOut =
      ((letterCrossFt W1 S1 W2 S2 ([x1] ++ inX ++ [xR]) ([yR] ++ inY ++ [y1])).rotate r).map some ∨
    sph.M.faceLabs sph.fOut =
      ((letterCrossFt W1 S1 W2 S2 ([x1] ++ inX ++ [xR]) ([yR] ++ inY ++ [y1])).rotate r).reverse.map
        some
  ft_top : ∀ v ∈ letterCrossFt W1 S1 W2 S2 ([x1] ++ inX ++ [xR]) ([yR] ++ inY ++ [y1]),
    v ∉ (sph.D (BandSphere.top n)).verts
  /-- The opening nodes. -/
  ports_src : ∀ v ∈ sph.ports, v ∈ [x1, xR, y1, yR] ++ G1 ++ G2 ++ inR ++ inL
  ports_top : ∀ v ∈ sph.ports, v ∉ (sph.D (BandSphere.top n)).verts
  /-- The sources in the graph. -/
  src_Z : ∀ v, Ma.HasVert v ∨ Mr.HasVert v → v ∉ Z
  src_Eout : ∀ c ∈ Ma.cells ++ Mr.cells, ∀ e ∈ c.edges, e ∉ Eout
  Vout_src : ∀ v ∈ Vout, Ma.HasVert v ∨ Mr.HasVert v → v ∈ sph.ports
  Vout_sph : ∀ v ∈ Vout, (sph.M.IsNode v ∨ ∃ c ∈ sph.cells, v ∈ c.verts) → v ∈ sph.ports
  cover_V : ∀ v, v < S.graph.n → v ∉ Z → v ∉ Vout → Ma.HasVert v ∨ Mr.HasVert v
  cover_E : ∀ e (h : e < S.graph.m), (S.graph.edge ⟨e, h⟩).1 ∉ Z →
    (S.graph.edge ⟨e, h⟩).2 ∉ Z → e ∉ Eout →
    (∃ c ∈ Ma.cells, e ∈ c.edges) ∨ ∃ c ∈ Mr.cells, e ∈ c.edges
  sites_out : ∀ v ∈ S.sites, v ∉ Vout ∧ v ∉ sph.insideV (BandSphere.top n)

/-- **The host of a crosscap**, as a statement (Lemma 10.7). From the data of
`LetterCrossHostInput`, there is a host rendition on the projective plane with one vortex cell
bounded by the top trace of `sph`.

Sketch of a proof.

1. *The near part.* Split the child sphere `sph.M` along the top trace (`NodeMap.splitSide`,
   `CycleSplit`) and keep the side of `fOut`. Its sealing face reads the top trace, and becomes the
   vortex cell. Its face `fOut` reads `letterCrossFt` (`ft_labs`).
2. *The far part of the annulus.* The chord `W1`, the boundary `X` between the ends of `W1` and
   `W2`, the chord `W2`, and the boundary `Y` between their other ends form a cycle of `Ma`. Split
   `Ma` along it and keep the side of `fsite`. The other side is the hole `fa` with the kept sides
   of `W1` and `W2`: a move that does not cross the cycle keeps this set. So `far_W1` and `far_W2`
   put `fsite` on the kept side.
3. *The middle of the rectangle.* In the same way, split `Mr` along `S1`, the boundary `X` between
   the ends of `S1` and `S2`, `S2`, and the boundary `Y`, and keep the side away from the cap `fr`.
4. *The paste.* Use the crosscap skeleton `crosscapBandSkeleton_full`. Its four corners are the
   ends nearer to the middle of the boundaries, at the four seams. Its boundaries are the common
   parts of the boundaries of the two far parts. Its other arcs are the chords together with the
   stretches of boundary between the ends of two chords at a seam. Paste the far part of the annulus
   into `f_outer`, the middle of the rectangle into `f_rect`, and the near part into `f_open`, with
   `NodeMap.pasteSimpleFace_by_faceLabs`. The faces match by `Ωa_eq`, `Ωr_eq` and `ft_labs`. The
   Euler characteristic is `1` and the map is not orientable, as for the skeleton, since each pasted
   map is a sphere.
5. *The cells.* A source cell with both faces on the kept side of a chord is a cell of `sph`. It
   goes to the host when its face `faceA` is on the `fOut` side of the top trace, and to the
   vortex otherwise. A cell with both faces on a far side goes to the host. A cell crossed by a
   chord (`OnCells`) has its two faces on the two sides of the chord. The paste joins them again
   across its chord, and its face in the host is the image of `faceA`. -/
def LetterCrossHostStatement : Prop :=
  ∀ (S : Society) (n : ℕ) (Z : Finset ℕ) (Vout Eout : Set ℕ) (sph : BandSphere S.graph n),
    LetterCrossHostInput S Z Vout Eout sph → Nonempty (LetterHost S Z Vout Eout sph .crosscap)

end

end MinorDecomp
