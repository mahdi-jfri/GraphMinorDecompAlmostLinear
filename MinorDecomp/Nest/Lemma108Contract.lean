module

public import MinorDecomp.Nest.Lemma107BandWords
public import MinorDecomp.Surface.Lemma101Contracts
import MinorDecomp.Wram.FastArithHook

/-!
# The program of Lemma 10.7 for the planar kind

The program of Lemma 10.8 (`lem:disk-split`) calls the program of Lemma 10.7
(`lem:band-step`) on a planar family. This file states what that program does, in
the form of the other contracts: one deterministic module whose entries meet their specifications.
The statement of Lemma 10.7 has two steps, and so does its program.

1. **The drawing** (`planarPictureSpec`). The input is a cylinder, the planar band on it with its
   linkage, the guards and the gap radial paths. Lemma 10.7 returns the ordinary part of the surface
   it draws. The output is this drawing, a `BandSphereData`, written as words
   (`BandSphereData.words`). Its band picture is `BandSphereData.toPicture`.
2. **The children** (`planarChildrenSpec`). The input is the same, with the words of such a drawing
   and an assignment of its picture at a level `m` (`Z₂` and the opening of each vertex). The
   children are read from the drawing. The output is the band with its two vortex
   cells and the two child cylinders (`BandChildren`), written as words (`childrenWords`).
3. **The constant** `D(p)`, as for one handle or one crosscap (`bandConstSpec`).

The time and memory are linear in the length of the input at fixed `p` and `n` ("The time is
linear at fixed parameters"), as in `Lemma107Contract` for one handle or one crosscap.
The words of the drawing hold the parts of the picture that the program of Lemma 10.8 reads: sets of
vertices and edges are written as masks (`setMask`), since a picture keeps them inside the graph.

`Lemma107PlanarContract h107` is the contract for the constant of `h107 : Lemma107KindHyp .planar`.
`lemma107PlanarContract` proves it for `lemma107Planar`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

@[expose] public section

/-- The opening of each vertex below `N` as a word: `0` for none, and `o + 1` for opening `o`. -/
def sideWords {k : ℕ} (N : ℕ) (side : ℕ → Option (Fin k)) : List ℕ :=
  List.ofFn fun v : Fin N =>
    match side v.1 with
    | none => 0
    | some o => o.1 + 1

namespace BandChildren

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  {pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap}
  {m q : ℕ} {hmq : m + q = 3 * n} {hq : 0 < q} {Z₂ : Finset ℕ}
  {side : ℕ → Option (Fin κ.openings)}

/-- The parts of the children: the band `B` (`Rendition.encode`), the vortex cell of each opening,
for each opening the vertex `vEmb u` of `S` for each vertex `u` of its child society, then the edge
`eEmb i` of `S` for each edge `i` of its child society, then its child cylinder (`encodeCylinder`),
and last the indices `rayEnd` of its gap radial paths. -/
noncomputable def childrenParts (bc : BandChildren pic m q hmq hq Z₂ side) : List (List ℕ) :=
  [bc.B.encode, List.ofFn fun o => (bc.holes o).1] ++
    List.ofFn (fun o => List.ofFn fun u : Fin (bc.S' o).graph.n => (bc.emb o).vEmb u) ++
    List.ofFn (fun o => List.ofFn fun i : Fin (bc.S' o).graph.m => (bc.emb o).eEmb i) ++
    List.ofFn (fun o =>
      encodeCylinder (bc.T' o) (bc.hR' o) (bc.arcChoice' o) (bc.hN' o) (bc.P' o)) ++
    List.ofFn (fun o => List.ofFn fun k => bc.rayEnd o k)

/-- The children written as words: `encParts` of `childrenParts`. -/
noncomputable def childrenWords (bc : BandChildren pic m q hmq hq Z₂ side) : List ℕ :=
  encParts bc.childrenParts

end BandChildren

/-- The input of the program of Lemma 10.7 for the planar kind: the numbers `p` and `n`, the
cylinder `(S, R, T, arcChoice, C, P)` with `s` cycles and `K` radial paths, the restriction cycle
`c`, the band of width `r` on the block radial paths `blk` with linkage `L`, the guards `Gd` on the
radial path pairs `gpairs`, and the gap radial paths `gap o` of each opening `o`. -/
structure Lemma107PlanarInput where
  /-- The order of the excluded clique. -/
  p : ℕ
  /-- The number of levels is `3n + 2`. -/
  n : ℕ
  /-- The society of the cylinder. -/
  S : Society
  /-- The rendition of the cylinder. -/
  R : Rendition
  /-- The traced map of the rendition. -/
  T : TracedMap S R
  /-- `R` is a rendition of `S`. -/
  hR : R.IsRendition S
  /-- The side chosen in each cell with two terminals. -/
  arcChoice : Fin R.cells.length → Bool
  /-- The number of cycles. -/
  s : ℕ
  /-- The cycles. -/
  C : Fin s → Cycle
  /-- The cycles form a nest. -/
  hN : T.IsNest hR C
  /-- The number of radial paths. -/
  K : ℕ
  /-- The radial paths. -/
  P : Fin K → Path
  /-- The restriction cycle. -/
  c : ℕ
  /-- The width of the band. -/
  r : ℕ
  /-- The block radial paths of the band. -/
  blk : Fin (BandKind.planar.blocks * r) → Fin K
  /-- The linkage of the band. -/
  L : List Path
  /-- The guards. -/
  Gd : List Path
  /-- The radial path pairs of the guards. -/
  gpairs : List (ℕ × ℕ)
  /-- The number of gap radial paths of each opening. -/
  nG : Fin BandKind.planar.openings → ℕ
  /-- The gap radial paths of each opening. -/
  gap : (o : Fin BandKind.planar.openings) → Fin (nG o) → Fin K

namespace Lemma107PlanarInput

/-- The parts of the input: the cylinder (`encodeCylinder`), the linkage and the guards
(`Transaction.encode`), the radial path pairs of the guards, the block radial paths, and the gap
radial paths of each opening. -/
noncomputable def parts (I : Lemma107PlanarInput) : List (List ℕ) :=
  [encodeCylinder I.T I.hR I.arcChoice I.hN I.P, (Transaction.mk I.L).encode,
      (Transaction.mk I.Gd).encode, I.gpairs.flatMap (fun x => [x.1, x.2]),
      List.ofFn fun j => (I.blk j).1] ++
    List.ofFn fun o => List.ofFn fun k => (I.gap o k).1

/-- The input written as words: `encParts` of `parts`. -/
noncomputable def enc (I : Lemma107PlanarInput) : List ℕ :=
  encParts I.parts

/-- The hypotheses of Lemma 10.7 for the planar kind (`Lemma107KindStatement D .planar`) on the
input, for the constant `D`. -/
def Pre (D : ℕ → ℕ) (I : Lemma107PlanarInput) : Prop :=
  5 ≤ I.p ∧ 10 ≤ I.n ∧ I.S.IsValid ∧ ¬ (completeGraph I.p).HasMinor I.S.graph ∧
  I.R.IsCylindrical ∧
  ∃ (hs : 0 < I.s) (hc : I.c < I.s),
    I.T.IsRays I.hR I.arcChoice I.hN hs I.P ∧
    I.c + D I.p * I.n < I.s ∧ D I.p * I.n ≤ I.r ∧ StrictMono I.blk ∧
    I.L.length = (BandKind.planar.pairs I.r).length ∧
    IsRayLinkage I.S I.P (bandRayPairs .planar I.r I.blk ++ I.gpairs) (I.L ++ I.Gd)
      (I.T.ringOuter I.hR I.arcChoice I.hN ⟨I.c, hc⟩) ∧
    (∀ x ∈ I.gpairs, OutsideBanks I.r I.blk x.1 ∧ OutsideBanks I.r I.blk x.2) ∧
    (∀ o, StrictMono (I.gap o)) ∧ ∀ o k, BandKind.planar.InGap I.r I.blk o.1 (I.gap o k).1

/-- The drawings of Lemma 10.7 for this input and the constant `D`. -/
abbrev Drawing (D : ℕ → ℕ) (I : Lemma107PlanarInput) : Type :=
  BandSphereData D I.p I.n I.T I.hR I.arcChoice I.hN I.P I.c .planar I.r I.blk I.L I.Gd I.gpairs
    I.nG I.gap

end Lemma107PlanarInput

/-- `out` is a correct output of the picture step on the input `I` for the constant `D`: the words
of a drawing of Lemma 10.7. -/
def IsPlanarPictureAnswer (D : ℕ → ℕ) (I : Lemma107PlanarInput) (out : List ℕ) : Prop :=
  ∃ d : I.Drawing D, out = d.words

/-- The time and memory of the picture step: `c (p, n)` times the length of the input plus one. -/
noncomputable def planarPictureCost (c : ℕ × ℕ → ℕ) (I : Lemma107PlanarInput) : ℕ :=
  c (I.p, I.n) * (I.enc.length + 1)

/-- Word-RAM specification of the picture step of Lemma 10.7 for the planar kind, for the constant
`D`, with time and memory `planarPictureCost c`: it draws the band. The index is the input and the
free memory left to the caller.

* **Arguments:** `[p, n, c, r, inPtr, inEnc.length, hp]`: the input is at `inPtr`.
* **Precondition:** the hypotheses of Lemma 10.7 for the planar kind (`Lemma107PlanarInput.Pre`).
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` is a correct output (`IsPlanarPictureAnswer`). -/
noncomputable def planarPictureSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) :
    Spec (Lemma107PlanarInput × ℕ) where
  pre := fun (I, rem) args => ⨆ (inPtr : ℕ) (hp : ℕ),
    ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧ I.Pre D ∧
      inPtr + I.enc.length < 2 ^ w ∧ hp + planarPictureCost c I + rem < 2 ^ w⌝ *
    Assn.list inPtr I.enc * Assn.free hp (planarPictureCost c I + rem) *
    $ (planarPictureCost c I : ℤ)
  post := fun (I, rem) args v => ⨆ (inPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [I.p, I.n, I.c, I.r, inPtr, I.enc.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + planarPictureCost c I ∧
      IsPlanarPictureAnswer D I out⌝ *
    Assn.list inPtr I.enc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v rem

/-- Logical index of the children step: the input `I` with its radial paths `hP`, a drawing `d`, an
assignment of its picture at level `m` (with `m + q = 3n`) that deletes the list `Z₂l` and gives
each vertex the opening `side`, and the free memory `rem` left to the caller. -/
structure PlanarChildrenIdx (D : ℕ → ℕ) where
  /-- The input of Lemma 10.7. -/
  I : Lemma107PlanarInput
  hs : 0 < I.s
  /-- The radial paths of the cylinder. -/
  hP : I.T.IsRays I.hR I.arcChoice I.hN hs I.P
  /-- The drawing. -/
  d : I.Drawing D
  /-- The level of the assignment. -/
  m : ℕ
  /-- The number of child cycles. -/
  q : ℕ
  hmq : m + q = 3 * I.n
  hq : 0 < q
  /-- The deletions of the assignment, as a list. -/
  Z₂l : List ℕ
  /-- The opening of each vertex. -/
  side : ℕ → Option (Fin BandKind.planar.openings)
  /-- The free memory left to the caller. -/
  rem : ℕ

namespace PlanarChildrenIdx

variable {D : ℕ → ℕ}

/-- The words of the assignment: the list `Z₂l`, then the opening of each vertex of `S`. -/
def asgEnc (idx : PlanarChildrenIdx D) : List ℕ :=
  encParts [idx.Z₂l, sideWords idx.I.S.graph.n idx.side]

/-- The words of the drawing. -/
noncomputable def drEnc (idx : PlanarChildrenIdx D) : List ℕ :=
  idx.d.words

/-- The band picture of the drawing. -/
abbrev pic (idx : PlanarChildrenIdx D) :=
  idx.d.toPicture idx.hP

/-- The hypotheses of the children step: those of Lemma 10.7 and an assignment of the picture of
the drawing. -/
def Pre (idx : PlanarChildrenIdx D) : Prop :=
  idx.I.Pre D ∧ idx.Z₂l.Nodup ∧ idx.pic.IsAssignment idx.m idx.Z₂l.toFinset idx.side

/-- The time and memory of the children step: `c (p, n)` times the length of its input plus
one. -/
noncomputable def cost (c : ℕ × ℕ → ℕ) (idx : PlanarChildrenIdx D) : ℕ :=
  c (idx.I.p, idx.I.n) * (idx.I.enc.length + idx.drEnc.length + idx.asgEnc.length + 1)

end PlanarChildrenIdx

/-- `out` is a correct output of the children step: the words of children of the picture of the
drawing for the assignment. -/
def IsPlanarChildrenAnswer {D : ℕ → ℕ} (idx : PlanarChildrenIdx D) (out : List ℕ) : Prop :=
  ∃ bc : BandChildren idx.pic idx.m idx.q idx.hmq idx.hq idx.Z₂l.toFinset idx.side,
    out = bc.childrenWords

/-- Word-RAM specification of the children step of Lemma 10.7 for the planar kind, for the constant
`D`, with time and memory `PlanarChildrenIdx.cost c`: it reads the children from the drawing.

* **Arguments:** `[p, n, c, r, m, inPtr, inEnc.length, drPtr, drEnc.length, asgPtr,
  asgEnc.length, hp]`: the input is at `inPtr`, the drawing at `drPtr`, and the assignment at
  `asgPtr`.
* **Precondition:** `PlanarChildrenIdx.Pre`.
* **Postcondition:** the program writes `(outPtr, out.length)` at `hp, hp + 1` and `out` at
  `outPtr`, where `out` is a correct output (`IsPlanarChildrenAnswer`). -/
noncomputable def planarChildrenSpec (w : ℕ) (D : ℕ → ℕ) (c : ℕ × ℕ → ℕ) :
    Spec (PlanarChildrenIdx D) where
  pre := fun idx args => ⨆ (inPtr : ℕ) (drPtr : ℕ) (asgPtr : ℕ) (hp : ℕ),
    ⌜args = [idx.I.p, idx.I.n, idx.I.c, idx.I.r, idx.m, inPtr, idx.I.enc.length, drPtr,
        idx.drEnc.length, asgPtr, idx.asgEnc.length, hp] ∧ idx.Pre ∧
      inPtr + idx.I.enc.length < 2 ^ w ∧ drPtr + idx.drEnc.length < 2 ^ w ∧
      asgPtr + idx.asgEnc.length < 2 ^ w ∧ hp + idx.cost c + idx.rem < 2 ^ w⌝ *
    Assn.list inPtr idx.I.enc * Assn.list drPtr idx.drEnc * Assn.list asgPtr idx.asgEnc *
    Assn.free hp (idx.cost c + idx.rem) * $ (idx.cost c : ℤ)
  post := fun idx args v =>
    ⨆ (inPtr : ℕ) (drPtr : ℕ) (asgPtr : ℕ) (hp : ℕ) (outPtr : ℕ) (out : List ℕ),
    ⌜args = [idx.I.p, idx.I.n, idx.I.c, idx.I.r, idx.m, inPtr, idx.I.enc.length, drPtr,
        idx.drEnc.length, asgPtr, idx.asgEnc.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + idx.cost c ∧
      IsPlanarChildrenAnswer idx out⌝ *
    Assn.list inPtr idx.I.enc * Assn.list drPtr idx.drEnc * Assn.list asgPtr idx.asgEnc *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

/-- **Module contract of the program of Lemma 10.7 for the planar kind** (`lem:band-step`), for the
constant `h107.D` of `h107 : Lemma107KindHyp .planar`: one deterministic module with an entry for
the drawing, an entry for the children, and an entry that computes `D(p)`. The drawing and children
steps take time and memory `c (p, n)` times the length of their input plus one, for a computable
`c`. The constant takes a computable time `T_D p`. The program of Lemma 10.8 calls these entries and
hands the words of the drawing from the first to the second unchanged. `lemma107PlanarContract`
proves this contract for `lemma107Planar`. -/
def Lemma107PlanarContract (h107 : Lemma107KindHyp .planar) : Prop :=
  ∃ (c : ℕ × ℕ → ℕ) (T_D : ℕ → ℕ), Computable c ∧ Computable T_D ∧
    ∃ (m : Module String) (pictureEntry childrenEntry constEntry : String),
      m.NoRand ∧ m.names.Nodup ∧ pictureEntry ∈ m.names ∧ childrenEntry ∈ m.names ∧
      constEntry ∈ m.names ∧
      ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
        Meets w p (idx pictureEntry) (planarPictureSpec w h107.D c) ∧
        Meets w p (idx childrenEntry) (planarChildrenSpec w h107.D c) ∧
        Meets w p (idx constEntry) (bandConstSpec w h107.D T_D)

end

end MinorDecomp
