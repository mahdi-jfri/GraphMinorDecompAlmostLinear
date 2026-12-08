/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunTabs
public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
import MinorDecomp.Wram.FastArithHook

/-!
# Plain Data of Stage (d) of the Planar Picture Program (`BandAlgoPlanarRunCyclesDefs`)

Stage (d) (`lpRunCycles`, call 20) computes the level cycles `D1 i`, `D2 i` and their traces
`Γ1 i`, `Γ2 i` of `planarCyclesDet` (`Nest/BandAlgoPlanarDet.lean`). The procedures of the stage
read plain lists, so that their proofs never unfold the pipeline. This file gives:

- `LpRunCycIn`: the plain data that the stage reads (the cylinder parts, the block list, `selAll`,
  `bX0`, `bY0`, the paths, the node mask and edge-cell table of `M_ref`, and the chord table);
- the level functions `LpRunCycIn.cycD` and `LpRunCycIn.cycΓ`, written as in `planarCyclesDet`
  but on this data (opening `o = 0` gives `D1`, `Γ1`; opening `o = 1` gives `D2`, `Γ2`);
- the facts that the procedures use: `LpRunCycIn.LevelOk` for one level and `LpRunCycIn.Ok` for
  the whole loop;
- `lpCsrTab`, the state of a CSR table (flat list and offsets) while the loop fills it.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The plain data read by stage (d). `E` bounds the length of the cylinder words. -/
structure LpRunCycIn where
  n : ℕ
  r : ℕ
  s : ℕ
  K : ℕ
  g : ℕ
  gn : ℕ
  E : ℕ
  cylPs : List (List ℕ)
  blk : List ℕ
  selAll : List ℕ
  bX0 : List ℕ
  bY0 : List ℕ
  rails : List Path
  isNode : List ℕ
  edgeCell : List ℕ
  chTab : List ℕ

namespace LpRunCycIn

variable (x : LpRunCycIn)

/-- The number of levels, `3n + 2`. -/
def nLev : ℕ := 3 * x.n + 2

/-- The part of the cylinder words that holds the vertices of cycle `g + 1 + i`. -/
def ringV (i : ℕ) : ℕ := 9 + (x.g + 1 + i)

/-- The part of the cylinder words that holds the edges of cycle `g + 1 + i`. -/
def ringE (i : ℕ) : ℕ := 9 + x.s + (x.g + 1 + i)

/-- The cycle of level `i`. -/
def ring (i : ℕ) : Cycle := ⟨x.cylPs.getD (x.ringV i) [], x.cylPs.getD (x.ringE i) []⟩

/-- The part of the cylinder words that holds the vertices of radial path `j`. -/
def rayV (j : ℕ) : ℕ := 9 + 2 * x.s + j

/-- The part of the cylinder words that holds the edges of radial path `j`. -/
def rayE (j : ℕ) : ℕ := 9 + 2 * x.s + x.K + j

/-- Radial path `j` of the cylinder. -/
def ray (j : ℕ) : Path := ⟨x.cylPs.getD (x.rayV j) [], x.cylPs.getD (x.rayE j) []⟩

/-- The radial path of the `X` side of path `k`. -/
def jX (k : ℕ) : ℕ := x.blk.getD (x.selAll.getD k 0) 0

/-- The radial path of the `Y` side of path `k`. -/
def jY (k : ℕ) : ℕ := x.blk.getD (2 * x.r - 1 - x.selAll.getD k 0) 0

/-- The last contact of the `X` radial path of path `k` with cycle `g`. -/
def bX (k : ℕ) : ℕ := x.bX0.getD (x.selAll.getD k 0) 0

/-- The last contact of the `Y` radial path of path `k` with cycle `g`. -/
def bY (k : ℕ) : ℕ := x.bY0.getD (x.selAll.getD k 0) 0

/-- The mask of the vertices of cycle `i`. -/
def mask (i : ℕ) : List ℕ := markListMask x.gn (x.ring i).verts

/-- The last contact of the `X` radial path of path `k` with the cycle of level `i`. -/
def cX (i k : ℕ) : ℕ := lastIdxInMask (x.mask i) (x.ray (x.jX k)).verts

/-- The last contact of the `Y` radial path of path `k` with the cycle of level `i`. -/
def cY (i k : ℕ) : ℕ := lastIdxInMask (x.mask i) (x.ray (x.jY k)).verts

/-- The vertex of the last contact `cX i k`. -/
def uX (i k : ℕ) : ℕ := (x.ray (x.jX k)).verts.getD (x.cX i k) 0

/-- The vertex of the last contact `cY i k`. -/
def uY (i k : ℕ) : ℕ := (x.ray (x.jY k)).verts.getD (x.cY i k) 0

/-- The right path of level `i`. -/
def kR (i : ℕ) : ℕ := 8 * x.n - 3 - i

/-- The middle path of path `k` at level `i`: the two radial path tails and the path. -/
def mid (i k : ℕ) : Path :=
  lcMidPath (x.ray (x.jX k)) (x.cX i k) (x.bX k) (x.rails.getD k ⟨[], []⟩) (x.ray (x.jY k))
    (x.cY i k) (x.bY k)

/-- The arc of the cycle of level `i` used by opening `o`. -/
def arc (o i : ℕ) : Path :=
  if o = 0 then
    lcCycleArcAvoiding (x.ring i) (x.uX i (x.kR i)) (x.uY i (x.kR i))
      [x.uX i (2 + i), x.uY i (2 + i)]
  else
    lcCycleArcAvoiding (x.ring i) (x.uY i (2 + i)) (x.uX i (2 + i))
      [x.uX i (x.kR i), x.uY i (x.kR i)]

/-- The middle path used by opening `o` at level `i` (reversed for `o = 0`). -/
def seg (o i : ℕ) : Path :=
  if o = 0 then (x.mid i (x.kR i)).reverse else x.mid i (2 + i)

/-- The level cycle of opening `o` at level `i`. -/
def cycD (o i : ℕ) : Cycle := spliceCycleDet [x.arc o i, x.seg o i]

/-- The trace of `cycD o i`, read from the tables. -/
def cycΓ (o i : ℕ) : List ℕ :=
  traceCycleDet (x.cycD o i) (fun v => decide (x.isNode.getD v 0 ≠ 0))
    (fun e => x.edgeCell.getD e 0) (chordLookup10 x.chTab)

/-- The length of the words of the paths. -/
def railLen : ℕ := (Transaction.mk x.rails).encode.length

/-- Radial path `j` read at level `i`: its parts lie in the cylinder words, it is a path on vertices
below `gn`, and its last contact with the cycle comes no later than `b` and lies on the cycle. -/
def RayOk (i j b : ℕ) : Prop :=
  x.rayE j < x.cylPs.length ∧
  (x.ray j).edges.length + 1 = (x.ray j).verts.length ∧
  (∀ v ∈ (x.ray j).verts, v < x.gn) ∧
  lastIdxInMask (x.mask i) (x.ray j).verts ≤ b ∧ b < (x.ray j).verts.length ∧
  (x.ray j).verts.getD (lastIdxInMask (x.mask i) (x.ray j).verts) 0 ∈ (x.ring i).verts

/-- Path `k` is a list entry with one more vertex than edges. -/
def RailOk (k : ℕ) : Prop :=
  k < x.rails.length ∧
  (x.rails.getD k ⟨[], []⟩).edges.length + 1 = (x.rails.getD k ⟨[], []⟩).verts.length

/-- The tables can trace the cycle `D`. -/
def TraceOk (D : Cycle) : Prop :=
  (∀ v ∈ D.verts, v < x.isNode.length) ∧
  (∀ e ∈ D.edges, e < x.edgeCell.length ∧ 10 * x.edgeCell.getD e 0 + 10 ≤ x.chTab.length)

/-- The facts of level `i`. -/
structure LevelOk (i : ℕ) : Prop where
  hring : x.ringE i < x.cylPs.length
  hC : (x.ring i).edges.length = (x.ring i).verts.length ∧ 0 < (x.ring i).verts.length ∧
    ∀ v ∈ (x.ring i).verts, v < x.gn
  hXR : x.RayOk i (x.jX (x.kR i)) (x.bX (x.kR i))
  hYR : x.RayOk i (x.jY (x.kR i)) (x.bY (x.kR i))
  hXL : x.RayOk i (x.jX (2 + i)) (x.bX (2 + i))
  hYL : x.RayOk i (x.jY (2 + i)) (x.bY (2 + i))
  hrR : x.RailOk (x.kR i)
  hrL : x.RailOk (2 + i)
  htr0 : x.TraceOk (x.cycD 0 i)
  htr1 : x.TraceOk (x.cycD 1 i)

/-- The facts of the whole loop. -/
structure Ok : Prop where
  hn : 10 ≤ x.n
  hcyl : (encParts x.cylPs).length ≤ x.E
  hgn : x.gn ≤ x.E
  hsel : x.selAll.length = 8 * x.n ∧ ∀ k < 8 * x.n, x.selAll.getD k 0 < x.r
  hblk : x.blk.length = 2 * x.r
  hbX : x.bX0.length = x.r ∧ x.bY0.length = x.r
  hlev : ∀ i < 3 * x.n + 2, x.LevelOk i

end LpRunCycIn

/-- The state of a CSR table while the loop fills it: the lists `Ls` written so far, then zeros,
in a flat list of `cap` words at `pF`, and their offsets, then zeros, in `nLev + 1` words at
`pO`. -/
def lpCsrTab (pF pO cap nLev : ℕ) (Ls : List (List ℕ)) : Assn :=
  Assn.list pF (Ls.flatten ++ List.replicate (cap - Ls.flatten.length) 0) *
  Assn.list pO (csrListOffs Ls ++ List.replicate (nLev - Ls.length) 0)

end

end MinorDecomp
