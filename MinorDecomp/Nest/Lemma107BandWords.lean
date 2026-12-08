module

public import MinorDecomp.Nest.Lemma107BandPic
public import MinorDecomp.Surface.CylEncode
import MinorDecomp.Wram.FastArithHook

/-!
# The drawing of a band written as words

Lemma 10.7 returns the ordinary part of the surface it draws, and its children
are read from that drawing by scanning the sides of the level cycles. The drawing is a
`BandSphereData`: one traced sphere per opening and the host rendition around them. This file
writes it as words, so that a program can hand it from the picture step to the children step.

* `BandSphere.words`: the map of the sphere, its two faces, its cells with their refinements, its
  opening nodes, its level cycles and their traces.
* `BandSphereData.words`: the deletions, the cycle index, the outstanding graph, the indices of the
  gap radial paths, the middle paths, each sphere with the masks of its closed insides and its
  vortex, and the host with its vortex cells.

Sets of vertices and edges are written as masks (`setMask`).
-/

namespace MinorDecomp

@[expose] public section

open Classical in
/-- One word per number below `N`: `1` if it lies in `X`, and `0` if not. -/
noncomputable def setMask (N : ℕ) (X : Set ℕ) : List ℕ :=
  List.ofFn fun v : Fin N => if v.1 ∈ X then 1 else 0

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- The refinement of cell `k` as words: the flags `faceA` and `faceB`, then for each ordered pair
`(a, b)` of its terminals, in the order of its terminals, the flag of the chord from `a` to `b`. -/
def refWords (k : Fin B.cells.length) : List ℕ :=
  [(B.refs k).faceA.1, (B.refs k).faceB.1] ++
    B.cells[k].ports.flatMap fun a => B.cells[k].ports.map fun b => ((B.refs k).chord a b).1

/-- The parts of a sphere: the map with its labels, the face of the opening, the outside face and
the number of cells, the opening nodes in order, each cell, the refinement of each cell, the
vertices and then the edges of each level cycle, and the flags of each trace. -/
def parts : List (List ℕ) :=
  [B.M.encode, [B.fOpen.1, B.fOut.1, B.cells.length], B.ports] ++
    List.ofFn (fun k : Fin B.cells.length => B.cells[k].encode) ++
    List.ofFn B.refWords ++
    List.ofFn (fun i => (B.D i).verts) ++ List.ofFn (fun i => (B.D i).edges) ++
    List.ofFn (fun i => (B.Γ i).map Fin.val)

/-- A sphere written as words: `encParts` of `parts`. -/
def words : List ℕ :=
  encParts B.parts

end BandSphere

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- The parts of the drawing of a band: the mask of the deletions `Z`, the cycle index `g`, the
masks of the outstanding vertices and edges, the indices `cut`, `join` and `enter` of the gap radial
paths of each opening, the middle paths of each family, each sphere (`BandSphere.words`), the masks
of the vertices and then of the edges of the closed insides of each sphere, the masks of the
vertices and of the edges of the vortex of each sphere, the host rendition, the vortex cell of each
opening in the host, and `1` for each opening whose terminals are the top trace reversed. -/
noncomputable def parts : List (List ℕ) :=
  [setMask S.graph.n d.Z, [d.g], setMask S.graph.n d.Vout, setMask S.graph.m d.Eout] ++
    List.ofFn (fun o => List.ofFn fun k => d.cut o k) ++
    List.ofFn (fun o => List.ofFn fun k => d.join o k) ++
    List.ofFn (fun o => List.ofFn fun k => d.enter o k) ++
    List.ofFn (fun φ => List.ofFn fun t => (d.sel φ t).1) ++
    List.ofFn (fun o => (d.sph o).words) ++
    (List.ofFn fun o => List.ofFn fun i => setMask S.graph.n ((d.sph o).insideV i)).flatten ++
    (List.ofFn fun o => List.ofFn fun i => setMask S.graph.m ((d.sph o).insideE i)).flatten ++
    List.ofFn (fun o => setMask S.graph.n (d.sph o).coreV) ++
    List.ofFn (fun o => setMask S.graph.m (d.sph o).coreE) ++
    [d.host.encode, List.ofFn fun o => (d.hole o).1, List.ofFn fun o => (d.rev o).toNat]

/-- The drawing of a band written as words: `encParts` of `parts`. -/
noncomputable def words : List ℕ :=
  encParts d.parts

end BandSphereData

end

end MinorDecomp
