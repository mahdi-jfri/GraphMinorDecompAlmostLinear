/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntrySph
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere words and the side words of the child entry (`letterChildCylPack`)

The child entry `letterChildCyl` (`Nest/BandAlgoLetterChildEntry.lean`) hands the core three
parts that the letter programs do not keep as tables: the words of the sphere, the mask of `Z₂`
and the side words. `letterChildCylPack` writes them in one run of cells from `pW`:

* the words of the sphere, by `letterChildCylSphW`, after `1 + 4 * F + 25` cells of scratch;
* then `nV` zeros, the mask of `Z₂ = ∅` (free cells are zeros already);
* then `nV` words `1`, by `fill`: the side words when every vertex goes to the opening `0`.

It is a procedure of its own so that the proof of `letterChildCyl` stays short.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- **The sphere words, the zeros and the side words.** It packs the sphere at `pW` (with `nL`
level cycles and traces), leaves `nV` zeros after the sphere words, writes `nV` words `1` after
the zeros, and returns the number of sphere words. -/
wram_def letterChildCylPack (sphW fillP : ℕ)
    (pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB,
      pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, nL, pW, nV) {
  sphLen := sphW(pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO,
    pFA, pFB, pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, nL, nL, pW)
  pSide := pW + 1 + 4 * nF + 25 + sphLen + nV
  z := fillP(pSide, nV, 1)
  return sphLen
}

/-- **Spec of `letterChildCylPack`.** The ghost input is the sphere record `sp`, its chord table
and the number `nV` of vertices. The tables of the sphere stay; the free cells at `pW` get the
scratch block, the words of the sphere, `nV` zeros and `nV` words `1`; the result is the number
of words of the sphere. -/
noncomputable def letterChildCylPackSpec (w : ℕ) : Spec (PlanarSphereDet × List ℕ × ℕ) where
  pre := fun (sp, chTab, nV) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ) (pDvF : ℕ)
      (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pW : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, sp.M.F, pPorts, sp.ports.length, pFace, pPF, pPO, pVF, pVO,
          pEF, pEO, pFA, pFB, pCh, sp.cells.length, sp.fOpen, sp.fOut, pDvF, pDvO, pDeF, pDeO,
          pGfF, pGfO, sp.D.length, pW, nV] ∧
        sp.Γ.length = sp.D.length ∧
        LetterChildCylSphOk w sp chTab pPorts pFace pPF pPO pVF pVO pEF pEO pFA pFB pCh pDvF
          pDvO pDeF pDeO pGfF pGfO ∧
        pW + letterChildCylSphSpace sp + nV + nV < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table sp.M.toMap) * Assn.list pT1 (mapT1Table sp.M.toMap) *
      Assn.list pT2 (mapT2Table sp.M.toMap) * Assn.list pLb (nodeMapLabEnc sp.M) *
      Assn.list pPorts sp.ports * Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF (sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (sp.cells.map Cell.ports)) *
      Assn.list pVF (sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (sp.cells.map Cell.verts)) *
      Assn.list pEF (sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (sp.cells.map Cell.edges)) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pCh chTab *
      Assn.list pDvF (sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (sp.D.map Cycle.verts)) *
      Assn.list pDeF (sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (sp.D.map Cycle.edges)) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.free pW (letterChildCylSphSpace sp + nV + nV)
  post := fun (sp, chTab, nV) args v =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ) (pDvF : ℕ)
      (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pW : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, sp.M.F, pPorts, sp.ports.length, pFace, pPF, pPO, pVF, pVO,
          pEF, pEO, pFA, pFB, pCh, sp.cells.length, sp.fOpen, sp.fOut, pDvF, pDvO, pDeF, pDeO,
          pGfF, pGfO, sp.D.length, pW, nV] ∧ v = (lpSphereWords sp).length⌝ *
      Assn.list pT0 (mapT0Table sp.M.toMap) * Assn.list pT1 (mapT1Table sp.M.toMap) *
      Assn.list pT2 (mapT2Table sp.M.toMap) * Assn.list pLb (nodeMapLabEnc sp.M) *
      Assn.list pPorts sp.ports * Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF (sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (sp.cells.map Cell.ports)) *
      Assn.list pVF (sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (sp.cells.map Cell.verts)) *
      Assn.list pEF (sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (sp.cells.map Cell.edges)) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pCh chTab *
      Assn.list pDvF (sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (sp.D.map Cycle.verts)) *
      Assn.list pDeF (sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (sp.D.map Cycle.edges)) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.block pW (1 + 4 * sp.M.F + 25) *
      Assn.list (pW + 1 + 4 * sp.M.F + 25) (lpSphereWords sp) *
      Assn.list (pW + letterChildCylSphSpace sp) (List.replicate nV 0) *
      Assn.list (pW + letterChildCylSphSpace sp + nV) (List.replicate nV 1)

/-- The time of `letterChildCylPack`: the sphere packer, `fill` on `nV` cells, and a few steps. -/
def letterChildCylPackCost (sp : PlanarSphereDet) (nV : ℕ) : ℕ :=
  letterChildCylSphWCost sp + 14 * nV + 200

end

public section

/-- The free cells of `letterChildCylPack`: the cells of the sphere, the `N` zeros and the `N`
cells of the side words, as a list of zeros for `fill`. -/
theorem letterChildCylPack_free_split (a S N : ℕ) :
    Assn.free a (S + N + N) =
      Assn.free a S * Assn.free (a + S) N * Assn.list (a + S + N) (List.replicate N 0) := by
  rw [Assn.free_add', Assn.free_add', ← Nat.add_assoc]
  rfl

set_option maxHeartbeats 1000000 in
/-- **`letterChildCylPack` meets `letterChildCylPackSpec`**, when the sphere packer and `fill`
meet theirs. -/
theorem letterChildCylPack_meets {w : ℕ} {p : Program} {fn sphW fillP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylPack sphW fillP))
    (hsphW : Meets w p sphW
      ((letterChildCylSphWSpec w).withCost fun x _ => letterChildCylSphWCost x.1))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p fn ((letterChildCylPackSpec w).withCost fun x _ =>
      letterChildCylPackCost x.1 x.2.2) := by
  sep_enter ⟨sp, chTab, nV⟩ with hΓ hok hfit hw10
  have hsps : letterChildCylSphSpace sp = 1 + 4 * sp.M.F + 25 + (lpSphereWords sp).length := rfl
  have hpc : letterChildCylPackCost sp nV = letterChildCylSphWCost sp + 14 * nV + 200 := rfl
  have hrl : (List.replicate nV 0).length = nV := List.length_replicate ..
  sep_apply (letterChildCylPack_free_split pW (letterChildCylSphSpace sp) nV)
  sep_step from (sp, chTab)
  sep_step
  sep_step from (List.replicate nV 0, 1)
  sep_apply (show Assn.free (pW + letterChildCylSphSpace sp) nV =
    Assn.list (pW + letterChildCylSphSpace sp) (List.replicate nV 0) from rfl)
  sep_apply (show Assn.list pSide (List.replicate (List.replicate nV 0).length 1) =
    Assn.list pSide (List.replicate nV 1) by rw [List.length_replicate])
  sep_step

end

end MinorDecomp
