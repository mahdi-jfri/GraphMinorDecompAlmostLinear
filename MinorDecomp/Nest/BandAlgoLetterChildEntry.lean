/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntryPack
public import MinorDecomp.Nest.BandAlgoLetterChildEntryUniq
public import MinorDecomp.Nest.L107ChildCylCoreSpec
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder entry of the letter programs (`letterChildCyl`)

Each letter program (crosscap, handle) ends with a call that writes the words of the child
cylinder of its band (Lemma 10.7, the level `m = 0`). The program that computes a child cylinder
is `l107ChildCylCore` (`Nest/L107ChildCylCoreSpec.lean`). It takes every part of the band data by
a pointer of its own: the words of the cylinder, the words of the sphere of the opening, the
masks of the core of the sphere and of the region, the mask of the extra deleted vertices `Z₂`,
the side of each vertex, and the gap radial paths with their cuts and joins.

The letter programs have all these parts as tables, except three.

* The words of the sphere. The programs keep the sphere as tables, and `letterChildCylSphW`
  (`Nest/BandAlgoLetterChildEntrySph.lean`) packs them into words.
* The mask of `Z₂`. At level `0` no extra vertex is deleted, so this mask is all zeros: free
  cells are zeros already.
* The side of each vertex. At level `0` every vertex goes to the one opening `0`, so every side
  word is `1` (`sideWords`).

`letterChildCylPack` (`Nest/BandAlgoLetterChildEntryPack.lean`) writes these three parts. So
`letterChildCyl` reads the number of vertices from the cylinder words, calls the pack, and calls
`"l107ChildCylCore"` with `m = 0` and `o = 0`. It stores the place and the length of the child
words in the first two cells of its memory, as the letter programs expect.

The spec `letterChildCylSpec` takes the band data as ghost input, with the facts that link its
parts to the tables as pure hypotheses (as the letter certificates state them,
`letterCrossDet_childParts`, `letterHandleDet_childParts`). Its post names the child of the
certificates, `(d.l107ChildOf …).some`. The core only says that it writes the words of *some*
child, so the proof uses that the words do not depend on the child (`letterChildCyl_encode_eq`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. The input, the space and the time -/

@[expose] public section

/-- Ghost input of `letterChildCyl`: the input `s` of the core (the band data and the level), the
record `sp` of the sphere of the opening with its chord table, and the tables of the program
that are masks and lists of the band data. -/
structure LetterChildCylInput where
  s : L107CylCoreInput
  sp : PlanarSphereDet
  chTab : List ℕ
  coreVL : List ℕ
  coreEL : List ℕ
  voutL : List ℕ
  eoutL : List ℕ
  cutL : List ℕ
  joinL : List ℕ

/-- The memory of `letterChildCyl`: linear in the words of the cylinder (`cylLen`), the words of
the sphere (`sphLen`) and the number `nG` of gap radial paths. -/
def letterChildCylSpace (n cylLen sphLen nG : ℕ) : ℕ :=
  400 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- The time of `letterChildCyl`, in the same form as its memory. -/
def letterChildCylCost (n cylLen sphLen nG : ℕ) : ℕ :=
  55000 * (n + 1) * (cylLen + sphLen + nG + 1)

/-- **The facts that link the tables to the band data**, at the level `0`:
* the level is `0`, no extra vertex is deleted, every vertex goes to the opening `s.o`, which is
  the opening `0`, not reversed, and its number of gap radial paths is `s.n`;
* the graph of the society is valid;
* the words of the sphere of `s.o` are those of `sp`, and the level cycles and traces of `sp` are
  `3 * s.n + 2`;
* the masks of the core of the sphere and of the outstanding sets, and the cuts and joins of the
  gap radial paths, are the lists of `x`. -/
def LetterChildCylParts (x : LetterChildCylInput) : Prop :=
  let s := x.s
  s.m = 0 ∧ s.Z₂ = ∅ ∧ s.side = (fun _ => some s.o) ∧ s.o.1 = 0 ∧ s.d.rev s.o = false ∧
    s.nG s.o = s.n ∧ s.S.graph.IsValid ∧
    (s.d.sph s.o).words = lpSphereWords x.sp ∧
    x.sp.D.length = 3 * s.n + 2 ∧ x.sp.Γ.length = 3 * s.n + 2 ∧
    setMask s.S.graph.n (s.d.sph s.o).coreV = x.coreVL ∧
    setMask s.S.graph.m (s.d.sph s.o).coreE = x.coreEL ∧
    setMask s.S.graph.n s.d.Vout = x.voutL ∧ setMask s.S.graph.m s.d.Eout = x.eoutL ∧
    List.ofFn (s.d.cut s.o) = x.cutL ∧ List.ofFn (s.d.join s.o) = x.joinL

/-- The words of the cylinder of the input. -/
noncomputable abbrev LetterChildCylInput.cylEnc (x : LetterChildCylInput) : List ℕ :=
  encodeCylinder x.s.T x.s.hR x.s.arcChoice x.s.hN x.s.P

/-- The child of the band data at the level of the input: the one of `l107ChildOf`. -/
noncomputable abbrev LetterChildCylInput.child (x : LetterChildCylInput) :=
  (x.s.d.l107ChildOf x.s.hmq x.s.hA x.s.o).some.ch

/-- The words of the child cylinder. -/
noncomputable abbrev LetterChildCylInput.out (x : LetterChildCylInput) : List ℕ :=
  encodeCylinder x.child.T_c x.child.hR_c x.child.arcChoice_c x.child.hN_c
    (x.s.d.childRay x.s.hP x.s.hmq x.child)

/-- The memory of the input: `letterChildCylSpace` of the lengths of its words. -/
noncomputable abbrev LetterChildCylInput.space (x : LetterChildCylInput) : ℕ :=
  letterChildCylSpace x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n

/-! ## 2. The procedure -/

/-- **The child cylinder entry.** It reads the number of parts, the length and the number of
vertices from the cylinder words. The pack writes from `pH + 2` the sphere words, `nV` zeros for
the mask of `Z₂` and `nV` side words `1`; the core runs after them. Then the entry stores the
place and the length of the child words at `pH` and `pH + 1`, and returns the end of its
memory. -/
wram_def letterChildCyl (packP coreP : ℕ)
    (n, cylP, gapP, pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
      pFA, pFB, pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE, pVout,
      pEout, pCut, pJoin, pH) {
  nParts := mem[cylP + 0]
  cylLen := mem[cylP + (nParts + 1)]
  gS := mem[cylP + 2]
  nV := mem[cylP + gS]
  sphLen := packP(pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
    pFA, pFB, pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, 3 * n + 2, pH + 2, nV)
  pSph := pH + 2 + 1 + 4 * nF + 25
  pZ := pSph + sphLen
  pSide := pZ + nV
  hc := pSide + nV
  v := coreP(n, 0, 0, 0, cylP, cylLen, pSph, sphLen, pCoreV, pCoreE, pVout, pEout, pZ, pSide,
    gapP, pCut, pJoin, n, hc)
  outP := mem[hc + 0]
  outLen := mem[hc + 1]
  mem[pH + 0] := outP
  mem[pH + 1] := outLen
  return pH + 400 * (n + 1) * (cylLen + sphLen + n + 1)
}

/-- The tables of `letterChildCyl` other than those of the sphere fit in words of size `w`. -/
def LetterChildCylFits (w : ℕ) (x : LetterChildCylInput)
    (cylP gapP pCoreV pCoreE pVout pEout pCut pJoin pH : ℕ) : Prop :=
  cylP + x.cylEnc.length < 2 ^ w ∧ gapP + x.s.n < 2 ^ w ∧
    pCoreV + x.s.S.graph.n < 2 ^ w ∧ pCoreE + x.s.S.graph.m < 2 ^ w ∧
    pVout + x.s.S.graph.n < 2 ^ w ∧ pEout + x.s.S.graph.m < 2 ^ w ∧
    pCut + x.s.n < 2 ^ w ∧ pJoin + x.s.n < 2 ^ w ∧ pH + x.space < 2 ^ w ∧ 10 < 2 ^ w

/-- **Spec of `letterChildCyl`.** Under `LetterChildCylParts x`, with its tables (the cylinder
words, the gap radial paths, the tables of the sphere, the masks of the core and of the outstanding
sets, and the cuts and joins) and `x.space` free cells at `pH`, the procedure keeps the tables,
writes the child words `out = x.out` at some `pCyl`, stores `(pCyl, out.length)` at `(pH, pH + 1)`,
and returns `pH + x.space`. -/
noncomputable def letterChildCylSpec (w : ℕ) : Spec LetterChildCylInput where
  pre := fun x args =>
    ⨆ (cylP : ℕ) (gapP : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ)
      (pDvF : ℕ) (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pCoreV : ℕ)
      (pCoreE : ℕ) (pVout : ℕ) (pEout : ℕ) (pCut : ℕ) (pJoin : ℕ) (pH : ℕ),
      ⌜args = [x.s.n, cylP, gapP, pT0, pT1, pT2, pLb, x.sp.M.F, pPorts, x.sp.ports.length, pFace,
          pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut,
          pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE, pVout, pEout, pCut, pJoin, pH] ∧
        LetterChildCylParts x ∧
        LetterChildCylSphOk w x.sp x.chTab pPorts pFace pPF pPO pVF pVO pEF pEO pFA pFB pCh
          pDvF pDvO pDeF pDeO pGfF pGfO ∧
        LetterChildCylFits w x cylP gapP pCoreV pCoreE pVout pEout pCut pJoin pH⌝ *
      Assn.list cylP x.cylEnc * Assn.list gapP (List.ofFn fun k => (x.s.gap x.s.o k).1) *
      Assn.list pT0 (mapT0Table x.sp.M.toMap) * Assn.list pT1 (mapT1Table x.sp.M.toMap) *
      Assn.list pT2 (mapT2Table x.sp.M.toMap) * Assn.list pLb (nodeMapLabEnc x.sp.M) *
      Assn.list pPorts x.sp.ports * Assn.list pFace (x.sp.cells.map Cell.face) *
      Assn.list pPF (x.sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (x.sp.cells.map Cell.ports)) *
      Assn.list pVF (x.sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (x.sp.cells.map Cell.verts)) *
      Assn.list pEF (x.sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (x.sp.cells.map Cell.edges)) *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs * Assn.list pCh x.chTab *
      Assn.list pDvF (x.sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (x.sp.D.map Cycle.verts)) *
      Assn.list pDeF (x.sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (x.sp.D.map Cycle.edges)) *
      Assn.list pGfF x.sp.Γ.flatten * Assn.list pGfO (csrListOffs x.sp.Γ) *
      Assn.list pCoreV x.coreVL * Assn.list pCoreE x.coreEL *
      Assn.list pVout x.voutL * Assn.list pEout x.eoutL *
      Assn.list pCut x.cutL * Assn.list pJoin x.joinL *
      Assn.free pH x.space
  post := fun x args v =>
    ⨆ (cylP : ℕ) (gapP : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ)
      (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ)
      (pDvF : ℕ) (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pCoreV : ℕ)
      (pCoreE : ℕ) (pVout : ℕ) (pEout : ℕ) (pCut : ℕ) (pJoin : ℕ) (pH : ℕ) (pCyl : ℕ)
      (out : List ℕ),
      ⌜args = [x.s.n, cylP, gapP, pT0, pT1, pT2, pLb, x.sp.M.F, pPorts, x.sp.ports.length, pFace,
          pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut,
          pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE, pVout, pEout, pCut, pJoin, pH] ∧
        out = x.out ∧ pH + 2 ≤ pCyl ∧ pCyl + out.length ≤ v ∧ v = pH + x.space⌝ *
      Assn.list cylP x.cylEnc * Assn.list gapP (List.ofFn fun k => (x.s.gap x.s.o k).1) *
      Assn.list pT0 (mapT0Table x.sp.M.toMap) * Assn.list pT1 (mapT1Table x.sp.M.toMap) *
      Assn.list pT2 (mapT2Table x.sp.M.toMap) * Assn.list pLb (nodeMapLabEnc x.sp.M) *
      Assn.list pPorts x.sp.ports * Assn.list pFace (x.sp.cells.map Cell.face) *
      Assn.list pPF (x.sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (x.sp.cells.map Cell.ports)) *
      Assn.list pVF (x.sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (x.sp.cells.map Cell.verts)) *
      Assn.list pEF (x.sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (x.sp.cells.map Cell.edges)) *
      Assn.list pFA x.sp.faceAs * Assn.list pFB x.sp.faceBs * Assn.list pCh x.chTab *
      Assn.list pDvF (x.sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (x.sp.D.map Cycle.verts)) *
      Assn.list pDeF (x.sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (x.sp.D.map Cycle.edges)) *
      Assn.list pGfF x.sp.Γ.flatten * Assn.list pGfO (csrListOffs x.sp.Γ) *
      Assn.list pCoreV x.coreVL * Assn.list pCoreE x.coreEL *
      Assn.list pVout x.voutL * Assn.list pEout x.eoutL *
      Assn.list pCut x.cutL * Assn.list pJoin x.joinL *
      (pH ↦ pCyl) * (pH + 1 ↦ out.length) * Assn.block (pH + 2) (pCyl - (pH + 2)) *
      Assn.list pCyl out * Assn.block (pCyl + out.length) (v - (pCyl + out.length))

end

end MinorDecomp
