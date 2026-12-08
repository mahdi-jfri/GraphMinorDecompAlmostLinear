/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterChildEntry
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Child-Cylinder Wrapper for Letter Bands (`BandAlgoLetterChildWrap`)

Unifies the descriptor-unpacking child-cylinder wrappers `letterChildCylHandle` (call 31 of the
handle program) and `letterChildCylCross` (call 29 of the crosscap program) on top of
`letterChildCyl` (`BandAlgoLetterChildEntry.lean`):

- `LetterChildOffsets`: the 26 sphere-descriptor slot offsets (`66` words for handle, `75` words
  for crosscap).
- `letterChildCylWrap`: one deterministic `wram_def` parameterized by `o : LetterChildOffsets`.
- `letterChildCylTables` and `letterChildCylPackedSpec`: pack the 29 table atoms of
  `letterChildCylSpec` into a single opaque assertion so symbolic execution runs over 6 atoms
  instead of 55.
- `letterChildCylWrap_tri`: proves the entire 32-load + call + return sequence once for both
  letter cases, yielding both `letterChildCylHandle_meets` and `letterChildCylCross_meets`
  without per-case symbolic execution.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

@[expose] public section

set_option genInjectivity false in
/-- Slot offsets of the 26 fields read from the Stage (d) sphere descriptor `pSD`, plus its
total length (`66` for handle, `75` for crosscap). -/
structure LetterChildOffsets where
  descLen : ℕ
  nF : ℕ
  fOpen : ℕ
  fOut : ℕ
  nc : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLb : ℕ
  pFace : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ
  pDvF : ℕ
  pDvO : ℕ
  pDeF : ℕ
  pDeO : ℕ
  pGfF : ℕ
  pGfO : ℕ
  pCoreV : ℕ
  pCoreE : ℕ

/-- **Unified child-cylinder wrapper** for handle and crosscap letter programs: reads the 26
sphere fields from `pSD` at offsets `o`, reads the 6 Stage (f) fields from `pAux` at slots
`0..4, 6`, and calls `childP` (`letterChildCyl`). -/
wram_def letterChildCylWrap (o : LetterChildOffsets) (childP : ℕ)
    (n, cylP, gapP, pSD, pAux, hpCyl) {
  nF := mem[pSD + {o.nF}]
  fOpen := mem[pSD + {o.fOpen}]
  fOut := mem[pSD + {o.fOut}]
  nc := mem[pSD + {o.nc}]
  pT0 := mem[pSD + {o.pT0}]
  pT1 := mem[pSD + {o.pT1}]
  pT2 := mem[pSD + {o.pT2}]
  pLb := mem[pSD + {o.pLb}]
  pFace := mem[pSD + {o.pFace}]
  pPF := mem[pSD + {o.pPF}]
  pPO := mem[pSD + {o.pPO}]
  pVF := mem[pSD + {o.pVF}]
  pVO := mem[pSD + {o.pVO}]
  pEF := mem[pSD + {o.pEF}]
  pEO := mem[pSD + {o.pEO}]
  pFA := mem[pSD + {o.pFA}]
  pFB := mem[pSD + {o.pFB}]
  pCh := mem[pSD + {o.pCh}]
  pDvF := mem[pSD + {o.pDvF}]
  pDvO := mem[pSD + {o.pDvO}]
  pDeF := mem[pSD + {o.pDeF}]
  pDeO := mem[pSD + {o.pDeO}]
  pGfF := mem[pSD + {o.pGfF}]
  pGfO := mem[pSD + {o.pGfO}]
  pCoreV := mem[pSD + {o.pCoreV}]
  pCoreE := mem[pSD + {o.pCoreE}]
  pPorts := mem[pAux + 0]
  pVout := mem[pAux + 1]
  pEout := mem[pAux + 2]
  pCut := mem[pAux + 3]
  pJoin := mem[pAux + 4]
  nPorts := mem[pAux + 6]
  r := childP(n, cylP, gapP, pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO,
    pEF, pEO, pFA, pFB, pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE,
    pVout, pEout, pCut, pJoin, hpCyl)
  return r
}

set_option genInjectivity false in
/-- The 29 table pointers passed to `letterChildCyl`. -/
structure LetterChildCylPtrs where
  cylP : ℕ
  gapP : ℕ
  pT0 : ℕ
  pT1 : ℕ
  pT2 : ℕ
  pLb : ℕ
  pPorts : ℕ
  pFace : ℕ
  pPF : ℕ
  pPO : ℕ
  pVF : ℕ
  pVO : ℕ
  pEF : ℕ
  pEO : ℕ
  pFA : ℕ
  pFB : ℕ
  pCh : ℕ
  pDvF : ℕ
  pDvO : ℕ
  pDeF : ℕ
  pDeO : ℕ
  pGfF : ℕ
  pGfO : ℕ
  pCoreV : ℕ
  pCoreE : ℕ
  pVout : ℕ
  pEout : ℕ
  pCut : ℕ
  pJoin : ℕ

/-- The 29 table atoms owned by `letterChildCylSpec`, packed into a single assertion. -/
noncomputable def letterChildCylTables (x : LetterChildCylInput) (pt : LetterChildCylPtrs) :
    Assn :=
  Assn.list pt.cylP x.cylEnc * Assn.list pt.gapP (List.ofFn fun k => (x.s.gap x.s.o k).1) *
  Assn.list pt.pT0 (mapT0Table x.sp.M.toMap) * Assn.list pt.pT1 (mapT1Table x.sp.M.toMap) *
  Assn.list pt.pT2 (mapT2Table x.sp.M.toMap) * Assn.list pt.pLb (nodeMapLabEnc x.sp.M) *
  Assn.list pt.pPorts x.sp.ports * Assn.list pt.pFace (x.sp.cells.map Cell.face) *
  Assn.list pt.pPF (x.sp.cells.map Cell.ports).flatten *
  Assn.list pt.pPO (csrListOffs (x.sp.cells.map Cell.ports)) *
  Assn.list pt.pVF (x.sp.cells.map Cell.verts).flatten *
  Assn.list pt.pVO (csrListOffs (x.sp.cells.map Cell.verts)) *
  Assn.list pt.pEF (x.sp.cells.map Cell.edges).flatten *
  Assn.list pt.pEO (csrListOffs (x.sp.cells.map Cell.edges)) *
  Assn.list pt.pFA x.sp.faceAs * Assn.list pt.pFB x.sp.faceBs * Assn.list pt.pCh x.chTab *
  Assn.list pt.pDvF (x.sp.D.map Cycle.verts).flatten *
  Assn.list pt.pDvO (csrListOffs (x.sp.D.map Cycle.verts)) *
  Assn.list pt.pDeF (x.sp.D.map Cycle.edges).flatten *
  Assn.list pt.pDeO (csrListOffs (x.sp.D.map Cycle.edges)) *
  Assn.list pt.pGfF x.sp.Γ.flatten * Assn.list pt.pGfO (csrListOffs x.sp.Γ) *
  Assn.list pt.pCoreV x.coreVL * Assn.list pt.pCoreE x.coreEL *
  Assn.list pt.pVout x.voutL * Assn.list pt.pEout x.eoutL *
  Assn.list pt.pCut x.cutL * Assn.list pt.pJoin x.joinL

/-- Packed form of `letterChildCylSpec` with the 29 table atoms bundled as one
`letterChildCylTables` atom and `pt : LetterChildCylPtrs` in the ghost input. -/
noncomputable def letterChildCylPackedSpec (w : ℕ) :
    Spec (LetterChildCylInput × LetterChildCylPtrs) where
  pre := fun (x, pt) args =>
    ⨆ (pH : ℕ),
      ⌜args = [x.s.n, pt.cylP, pt.gapP, pt.pT0, pt.pT1, pt.pT2, pt.pLb, x.sp.M.F, pt.pPorts,
          x.sp.ports.length, pt.pFace, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pFA,
          pt.pFB, pt.pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut, pt.pDvF, pt.pDvO, pt.pDeF,
          pt.pDeO, pt.pGfF, pt.pGfO, pt.pCoreV, pt.pCoreE, pt.pVout, pt.pEout, pt.pCut, pt.pJoin,
          pH] ∧
        LetterChildCylParts x ∧
        LetterChildCylSphOk w x.sp x.chTab pt.pPorts pt.pFace pt.pPF pt.pPO pt.pVF pt.pVO pt.pEF
          pt.pEO pt.pFA pt.pFB pt.pCh pt.pDvF pt.pDvO pt.pDeF pt.pDeO pt.pGfF pt.pGfO ∧
        LetterChildCylFits w x pt.cylP pt.gapP pt.pCoreV pt.pCoreE pt.pVout pt.pEout pt.pCut
          pt.pJoin pH⌝ *
      letterChildCylTables x pt * Assn.free pH x.space
  post := fun (x, pt) args v =>
    ⨆ (pH : ℕ) (pCyl : ℕ) (out : List ℕ),
      ⌜args = [x.s.n, pt.cylP, pt.gapP, pt.pT0, pt.pT1, pt.pT2, pt.pLb, x.sp.M.F, pt.pPorts,
          x.sp.ports.length, pt.pFace, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO, pt.pFA,
          pt.pFB, pt.pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut, pt.pDvF, pt.pDvO, pt.pDeF,
          pt.pDeO, pt.pGfF, pt.pGfO, pt.pCoreV, pt.pCoreE, pt.pVout, pt.pEout, pt.pCut, pt.pJoin,
          pH] ∧
        out = x.out ∧ pH + 2 ≤ pCyl ∧ pCyl + out.length ≤ v ∧ v = pH + x.space⌝ *
      letterChildCylTables x pt *
      (pH ↦ pCyl) * (pH + 1 ↦ out.length) * Assn.block (pH + 2) (pCyl - (pH + 2)) *
      Assn.list pCyl out * Assn.block (pCyl + out.length) (v - (pCyl + out.length))

/-- Convert `Meets` for `letterChildCylSpec` into `Meets` for `letterChildCylPackedSpec`. -/
theorem letterChildCylPacked_meets {w : ℕ} {p : Program} {childP : ℕ}
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n)) :
    Meets w p childP ((letterChildCylPackedSpec w).withCost fun x _ =>
      letterChildCylCost x.1.s.n x.1.cylEnc.length (lpSphereWords x.1.sp).length x.1.s.n) := by
  rcases hchild with ⟨body, hbody, htri⟩
  refine ⟨body, hbody, fun ⟨x, pt⟩ args => ?_⟩
  by_cases hA : ∃ pH₀, args = [x.s.n, pt.cylP, pt.gapP, pt.pT0, pt.pT1, pt.pT2, pt.pLb, x.sp.M.F,
      pt.pPorts, x.sp.ports.length, pt.pFace, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO,
      pt.pFA, pt.pFB, pt.pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut, pt.pDvF, pt.pDvO, pt.pDeF,
      pt.pDeO, pt.pGfF, pt.pGfO, pt.pCoreV, pt.pCoreE, pt.pVout, pt.pEout, pt.pCut, pt.pJoin, pH₀]
  · obtain ⟨pH₀, hargs_eq⟩ := hA
    refine (htri x args).conseq (fun ρ => ?_) (fun o ρ => ?_)
    · dsimp only [Spec.withCost, letterChildCylPackedSpec, letterChildCylSpec]
      refine le_trans (Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le ?_ le_rfl))
        (Assn.le_mul_gc _)
      refine iSup_le fun pH => ?_
      refine le_trans ?_ (Assn.le_iSup_of pt.cylP
        (Assn.le_iSup_of pt.gapP (Assn.le_iSup_of pt.pT0 (Assn.le_iSup_of pt.pT1
        (Assn.le_iSup_of pt.pT2 (Assn.le_iSup_of pt.pLb (Assn.le_iSup_of pt.pPorts
        (Assn.le_iSup_of pt.pFace (Assn.le_iSup_of pt.pPF (Assn.le_iSup_of pt.pPO
        (Assn.le_iSup_of pt.pVF (Assn.le_iSup_of pt.pVO (Assn.le_iSup_of pt.pEF
        (Assn.le_iSup_of pt.pEO (Assn.le_iSup_of pt.pFA (Assn.le_iSup_of pt.pFB
        (Assn.le_iSup_of pt.pCh (Assn.le_iSup_of pt.pDvF (Assn.le_iSup_of pt.pDvO
        (Assn.le_iSup_of pt.pDeF (Assn.le_iSup_of pt.pDeO (Assn.le_iSup_of pt.pGfF
        (Assn.le_iSup_of pt.pGfO (Assn.le_iSup_of pt.pCoreV (Assn.le_iSup_of pt.pCoreE
        (Assn.le_iSup_of pt.pVout (Assn.le_iSup_of pt.pEout (Assn.le_iSup_of pt.pCut
        (Assn.le_iSup_of pt.pJoin (Assn.le_iSup_of pH le_rfl))))))))))))))))))))))))))))))
      dsimp only [letterChildCylTables]; simp only [mul_assoc]; exact le_rfl
    · dsimp only [Spec.withCost, letterChildCylPackedSpec, letterChildCylSpec]
      refine iSup_le fun cylP => iSup_le fun gapP => iSup_le fun pT0 => iSup_le fun pT1 =>
        iSup_le fun pT2 => iSup_le fun pLb => iSup_le fun pPorts => iSup_le fun pFace =>
        iSup_le fun pPF => iSup_le fun pPO => iSup_le fun pVF => iSup_le fun pVO =>
        iSup_le fun pEF => iSup_le fun pEO => iSup_le fun pFA => iSup_le fun pFB =>
        iSup_le fun pCh => iSup_le fun pDvF => iSup_le fun pDvO => iSup_le fun pDeF =>
        iSup_le fun pDeO => iSup_le fun pGfF => iSup_le fun pGfO => iSup_le fun pCoreV =>
        iSup_le fun pCoreE => iSup_le fun pVout => iSup_le fun pEout => iSup_le fun pCut =>
        iSup_le fun pJoin => iSup_le fun pH => iSup_le fun pCyl => iSup_le fun out => ?_
      simp only [mul_assoc]
      rw [Assn.pure_mul_le]
      rintro ⟨hargs, hout, hlo, hhi, hv⟩
      have harg_eq : [x.s.n, pt.cylP, pt.gapP, pt.pT0, pt.pT1, pt.pT2, pt.pLb, x.sp.M.F,
          pt.pPorts, x.sp.ports.length, pt.pFace, pt.pPF, pt.pPO, pt.pVF, pt.pVO, pt.pEF, pt.pEO,
          pt.pFA, pt.pFB, pt.pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut, pt.pDvF, pt.pDvO,
          pt.pDeF, pt.pDeO, pt.pGfF, pt.pGfO, pt.pCoreV, pt.pCoreE, pt.pVout, pt.pEout, pt.pCut,
          pt.pJoin, pH₀] =
          [x.s.n, cylP, gapP, pT0, pT1, pT2, pLb, x.sp.M.F, pPorts, x.sp.ports.length, pFace, pPF,
          pPO, pVF, pVO, pEF, pEO, pFA, pFB, pCh, x.sp.cells.length, x.sp.fOpen, x.sp.fOut, pDvF,
          pDvO, pDeF, pDeO, pGfF, pGfO, pCoreV, pCoreE, pVout, pEout, pCut, pJoin, pH] :=
        hargs_eq.symm.trans hargs
      simp only [List.cons.injEq] at harg_eq
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
        harg_eq
      refine le_trans ?_ (le_trans (Assn.le_iSup_of pH₀ (Assn.le_iSup_of pCyl
        (Assn.le_iSup_of out le_rfl))) (Assn.le_mul_gc _))
      exact Assn.le_pure_mul ⟨hargs_eq, hout, hlo, hhi, hv⟩
        (by dsimp only [letterChildCylTables]; simp only [mul_assoc]; exact le_rfl)
  · intro st ω h₀ hf c hpre _ _ _ _
    exfalso
    dsimp only [Spec.withCost, letterChildCylPackedSpec] at hpre
    rcases Assn.mul_apply.mp hpre with ⟨_, _, _, _, _, _, _, _, h1⟩
    rcases Assn.mul_apply.mp h1 with ⟨_, _, _, _, _, _, _, h2, _⟩
    simp only [Assn.iSup_apply] at h2
    rcases h2 with ⟨pH, h3⟩
    rcases Assn.mul_apply.mp h3 with ⟨_, _, _, _, _, _, _, h4, _⟩
    rcases Assn.mul_apply.mp h4 with ⟨_, _, _, _, _, _, _, h5, _⟩
    exact hA ⟨pH, (Assn.pure_apply.mp h5).1.1⟩

/-- All 26 offsets of `o` lie strictly below `o.descLen`, and `D` holds the exact 26 values
expected by `letterChildCyl` for `(x, pt)`. -/
def LetterChildOffsets.Matches (o : LetterChildOffsets) (D : List ℕ)
    (x : LetterChildCylInput) (pt : LetterChildCylPtrs) : Prop :=
  D.length = o.descLen ∧
  o.nF < o.descLen ∧ o.fOpen < o.descLen ∧ o.fOut < o.descLen ∧ o.nc < o.descLen ∧
  o.pT0 < o.descLen ∧ o.pT1 < o.descLen ∧ o.pT2 < o.descLen ∧ o.pLb < o.descLen ∧
  o.pFace < o.descLen ∧ o.pPF < o.descLen ∧ o.pPO < o.descLen ∧
  o.pVF < o.descLen ∧ o.pVO < o.descLen ∧ o.pEF < o.descLen ∧ o.pEO < o.descLen ∧
  o.pFA < o.descLen ∧ o.pFB < o.descLen ∧ o.pCh < o.descLen ∧
  o.pDvF < o.descLen ∧ o.pDvO < o.descLen ∧ o.pDeF < o.descLen ∧ o.pDeO < o.descLen ∧
  o.pGfF < o.descLen ∧ o.pGfO < o.descLen ∧ o.pCoreV < o.descLen ∧ o.pCoreE < o.descLen ∧
  D.getD o.nF 0 = x.sp.M.F ∧ D.getD o.fOpen 0 = x.sp.fOpen ∧ D.getD o.fOut 0 = x.sp.fOut ∧
  D.getD o.nc 0 = x.sp.cells.length ∧
  D.getD o.pT0 0 = pt.pT0 ∧ D.getD o.pT1 0 = pt.pT1 ∧ D.getD o.pT2 0 = pt.pT2 ∧
  D.getD o.pLb 0 = pt.pLb ∧ D.getD o.pFace 0 = pt.pFace ∧
  D.getD o.pPF 0 = pt.pPF ∧ D.getD o.pPO 0 = pt.pPO ∧
  D.getD o.pVF 0 = pt.pVF ∧ D.getD o.pVO 0 = pt.pVO ∧
  D.getD o.pEF 0 = pt.pEF ∧ D.getD o.pEO 0 = pt.pEO ∧
  D.getD o.pFA 0 = pt.pFA ∧ D.getD o.pFB 0 = pt.pFB ∧ D.getD o.pCh 0 = pt.pCh ∧
  D.getD o.pDvF 0 = pt.pDvF ∧ D.getD o.pDvO 0 = pt.pDvO ∧
  D.getD o.pDeF 0 = pt.pDeF ∧ D.getD o.pDeO 0 = pt.pDeO ∧
  D.getD o.pGfF 0 = pt.pGfF ∧ D.getD o.pGfO 0 = pt.pGfO ∧
  D.getD o.pCoreV 0 = pt.pCoreV ∧ D.getD o.pCoreE 0 = pt.pCoreE

/-- The 7-word auxiliary descriptor `A` holds the 6 fields expected by `letterChildCyl`. -/
def LetterChildAuxMatches (A : List ℕ) (x : LetterChildCylInput) (pt : LetterChildCylPtrs) : Prop :=
  A.length = 7 ∧
  A.getD 0 0 = pt.pPorts ∧ A.getD 1 0 = pt.pVout ∧ A.getD 2 0 = pt.pEout ∧
  A.getD 3 0 = pt.pCut ∧ A.getD 4 0 = pt.pJoin ∧ A.getD 6 0 = x.sp.ports.length

/-- **Unified symbolic execution of `letterChildCylWrap`:** executes all 32 descriptor reads, the
36-argument call to `letterChildCyl`, and the return over only 6 heap atoms, once for both the
handle and crosscap letter programs. -/
theorem letterChildCylWrap_se {w : ℕ} {p : Program} {o : LetterChildOffsets} {childP : ℕ}
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n))
    (x : LetterChildCylInput) (pt : LetterChildCylPtrs)
    (pSD pAux hpCyl rem cost : ℕ) (D A : List ℕ) (Frame : Assn)
    (hD : o.Matches D x pt) (hA : LetterChildAuxMatches A x pt)
    (hSD : pSD + o.descLen < 2 ^ w) (hAux : pAux + 7 < 2 ^ w)
    (hparts : LetterChildCylParts x)
    (hok : LetterChildCylSphOk w x.sp x.chTab pt.pPorts pt.pFace pt.pPF pt.pPO pt.pVF pt.pVO
      pt.pEF pt.pEO pt.pFA pt.pFB pt.pCh pt.pDvF pt.pDvO pt.pDeF pt.pDeO pt.pGfF pt.pGfO)
    (hfits : LetterChildCylFits w x pt.cylP pt.gapP pt.pCoreV pt.pCoreE pt.pVout pt.pEout
      pt.pCut pt.pJoin hpCyl)
    (hcost : letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n + 5000 ≤
      cost)
    (Q : Outcome → Regs → Assn)
    (hQ : ∀ (pCyl : ℕ) (regs : Regs),
      hpCyl + 2 ≤ pCyl → pCyl + x.out.length ≤ hpCyl + x.space →
      Assn.list pSD D * Assn.list pAux A * letterChildCylTables x pt * Frame *
      (hpCyl ↦ pCyl) * (hpCyl + 1 ↦ x.out.length) *
      Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
      Assn.list pCyl x.out *
      Assn.block (pCyl + x.out.length) (hpCyl + x.space - (pCyl + x.out.length)) *
      Assn.free (hpCyl + x.space) rem * Assn.gc ≤
        Q (Outcome.returned (hpCyl + x.space)) regs * Assn.gc) :
    let names := ["n", "cylP", "gapP", "pSD", "pAux", "hpCyl",
      "nF", "fOpen", "fOut", "nc", "pT0", "pT1", "pT2", "pLb", "pFace",
      "pPF", "pPO", "pVF", "pVO", "pEF", "pEO", "pFA", "pFB", "pCh",
      "pDvF", "pDvO", "pDeF", "pDeO", "pGfF", "pGfO", "pCoreV", "pCoreE",
      "pPorts", "pVout", "pEout", "pCut", "pJoin", "nPorts", "r"]
    let args := [x.s.n, pt.cylP, pt.gapP, pSD, pAux, hpCyl,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0]
    let Hs : List Assn :=
      [Assn.list pSD D, Assn.list pAux A, letterChildCylTables x pt, Frame,
       Assn.free hpCyl x.space, Assn.free (hpCyl + x.space) rem]
    SE w p names args (↑cost) Hs (letterChildCylWrap o childP) Q := by
  have hpacked := letterChildCylPacked_meets hchild
  clear hchild
  obtain ⟨hDL, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15,
    ho16, ho17, ho18, ho19, ho20, ho21, ho22, ho23, ho24, ho25, ho26,
    hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15,
    hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26⟩ := hD
  obtain ⟨hAL, ha0, ha1, ha2, ha3, ha4, ha6⟩ := hA
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17 hs18 hs19 hs20 hs21 hs22 hs23 hs24 hs25 hs26 ha0 ha1 ha2 ha3 ha4 ha6
  dsimp only [letterChildCylWrap]
  iterate 32 sep_step
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15,
    hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26,
    ha0, ha1, ha2, ha3, ha4, ha6] at *
  rw [hnF, hfOpen, hfOut, hnc, hpT0, hpT1, hpT2, hpLb, hpFace, hpPF, hpPO, hpVF, hpVO,
    hpEF, hpEO, hpFA, hpFB, hpCh, hpDvF, hpDvO, hpDeF, hpDeO, hpGfF, hpGfO, hpCoreV, hpCoreE]
  clear hDL hAL ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 ho10 ho11 ho12 ho13 ho14 ho15
    ho16 ho17 ho18 ho19 ho20 ho21 ho22 ho23 ho24 ho25 ho26
    hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15
    hs16 hs17 hs18 hs19 hs20 hs21 hs22 hs23 hs24 hs25 hs26
    ha0 ha1 ha2 ha3 ha4 ha6 hSD hAux
    hnF hfOpen hfOut hnc hpT0 hpT1 hpT2 hpLb hpFace hpPF hpPO hpVF hpVO
    hpEF hpEO hpFA hpFB hpCh hpDvF hpDvO hpDeF hpDeO hpGfF hpGfO hpCoreV hpCoreE
  sep_step from (x, pt) with hOutEq hpCylLo hpCylHi hrEq
  rw [hOutEq, hrEq]
  sep_step
  refine le_trans ?_ (hQ pCyl _ hpCylLo (by rw [← hOutEq]; exact hpCylHi))
  sep_entail

/-- Wrapper around `letterChildCylWrap_se` for callers whose precondition owns three grouped
table assertions `T1`, `T2`, `T3` plus `Assn.free hpCyl (space + rem)` with `space = x.space`.
Rewrites `T1 * T2 * T3` to the 4-atom form before calling `letterChildCylWrap_se` and restores
`T1 * T2 * T3` inside `hQ`, so callers perform zero symbolic execution steps. -/
theorem letterChildCylWrap_se_of_tabs {w : ℕ} {p : Program} {o : LetterChildOffsets} {childP : ℕ}
    (hchild : Meets w p childP ((letterChildCylSpec w).withCost fun x _ =>
      letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n))
    (x : LetterChildCylInput) (pt : LetterChildCylPtrs)
    (pSD pAux hpCyl space rem cost : ℕ) (D A : List ℕ) (T1 T2 T3 Frame : Assn)
    (hSpace : space = x.space)
    (hTabs : T1 * T2 * T3 =
      Assn.list pSD D * Assn.list pAux A * letterChildCylTables x pt * Frame)
    (hD : o.Matches D x pt) (hA : LetterChildAuxMatches A x pt)
    (hSD : pSD + o.descLen < 2 ^ w) (hAux : pAux + 7 < 2 ^ w)
    (hparts : LetterChildCylParts x)
    (hok : LetterChildCylSphOk w x.sp x.chTab pt.pPorts pt.pFace pt.pPF pt.pPO pt.pVF pt.pVO
      pt.pEF pt.pEO pt.pFA pt.pFB pt.pCh pt.pDvF pt.pDvO pt.pDeF pt.pDeO pt.pGfF pt.pGfO)
    (hfits : LetterChildCylFits w x pt.cylP pt.gapP pt.pCoreV pt.pCoreE pt.pVout pt.pEout
      pt.pCut pt.pJoin hpCyl)
    (hcost : letterChildCylCost x.s.n x.cylEnc.length (lpSphereWords x.sp).length x.s.n + 5000 ≤
      cost)
    (Q : Outcome → Regs → Assn)
    (hQ : ∀ (pCyl : ℕ) (regs : Regs),
      hpCyl + 2 ≤ pCyl → pCyl + x.out.length ≤ hpCyl + x.space →
      T1 * T2 * T3 *
      (hpCyl ↦ pCyl) * (hpCyl + 1 ↦ x.out.length) *
      Assn.block (hpCyl + 2) (pCyl - (hpCyl + 2)) *
      Assn.list pCyl x.out *
      Assn.block (pCyl + x.out.length) (hpCyl + x.space - (pCyl + x.out.length)) *
      Assn.free (hpCyl + x.space) rem * Assn.gc ≤
        Q (Outcome.returned (hpCyl + x.space)) regs * Assn.gc) :
    let names := ["n", "cylP", "gapP", "pSD", "pAux", "hpCyl",
      "nF", "fOpen", "fOut", "nc", "pT0", "pT1", "pT2", "pLb", "pFace",
      "pPF", "pPO", "pVF", "pVO", "pEF", "pEO", "pFA", "pFB", "pCh",
      "pDvF", "pDvO", "pDeF", "pDeO", "pGfF", "pGfO", "pCoreV", "pCoreE",
      "pPorts", "pVout", "pEout", "pCut", "pJoin", "nPorts", "r"]
    let args := [x.s.n, pt.cylP, pt.gapP, pSD, pAux, hpCyl,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0]
    SE w p names args (↑cost) [T1, T2, T3, Assn.free hpCyl (space + rem)]
      (letterChildCylWrap o childP) Q := by
  have hProd : ([T1, T2, T3, Assn.free hpCyl (space + rem)] : List Assn).prod =
      ([Assn.list pSD D, Assn.list pAux A, letterChildCylTables x pt, Frame,
        Assn.free hpCyl x.space, Assn.free (hpCyl + x.space) rem] : List Assn).prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rw [hTabs, hSpace, Assn.free_add']
    simp only [mul_assoc]
  unfold SE
  rw [hProd]
  exact letterChildCylWrap_se hchild x pt pSD pAux hpCyl rem cost D A Frame hD hA hSD hAux
    hparts hok hfits hcost Q fun pCyl regs hlo hhi => by
      rw [← hTabs]
      exact hQ pCyl regs hlo hhi

end

end MinorDecomp
