module

public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131SphereDriver
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Phase-3 Trace & Reusable Peel Composed Drivers for Lemma 13.1

Composes the verified boundary-tracing and map-peeling primitives for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026) into small single-purpose
sub-drivers (each at most 20 statements and at most 3 procedure calls):

- `l131FillPeelHead` and `l131FillPeelTailRec`: populate the 17-word `PeelDesc` descriptor (reused
  by both Phase 3's sphere peel and Phase 4's working-cylinder peel).
- `l131Phase3TraceAllocA` and `l131PeelBufAlloc`: bump-allocate the boundary-tracing scratch buffers
  and the 9-array map-peeling buffer block (the latter reused by both Phase 3 and Phase 4).
- `l131Phase3TraceTracks`: invokes `traceBoundaryTrack` for `ℓ = 2` (`Γ_e`) and `ℓ = σ + 5` (`Γ_w`).
- `l131PeelRunWithFaces`: fills `PeelDesc`, runs `peelFromDesc`, and reads the peeled boundary face
  `otn[t2[C'[0]]]` and image of the designated side flag `otn[fSide]` (reused by both Phase 3 and
  Phase 4).
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

private lemma free_split_p3t (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private class P3PullFree (a n : ℕ) (Hs : List Assn) (Hs' : outParam (List Assn)) : Prop where
  perm : Hs.Perm (Assn.free a n :: Hs')

private instance (a n : ℕ) (Hs : List Assn) : P3PullFree a n (Assn.free a n :: Hs) Hs where
  perm := List.Perm.refl _

private instance (a n : ℕ) (x : Assn) (Hs Hs' : List Assn) [h : P3PullFree a n Hs Hs'] :
    P3PullFree a n (x :: Hs) (x :: Hs') where
  perm := (List.Perm.cons x h.perm).trans (List.Perm.swap _ _ _)

private theorem p3_pull_free_to_tank {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {a n : ℕ} {Hs Hs' : List Assn} [hp : P3PullFree a n Hs Hs']
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Assn.tank a n :: Hs') s Q) :
    SE w p names l c Hs s Q := by
  unfold SE at h ⊢
  have hprod : Hs.prod = Assn.free a n * Hs'.prod := by
    rw [hp.perm.prod_eq, List.prod_cons]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Assn.tank a n :: Hs').prod) := by
    funext ρ
    rw [hprod, List.prod_cons, Assn.tank]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-! ## 1. Reusable `PeelDesc` Writers and Bump Allocators -/

@[expose] public section

/-- Write words `0 .. 7` of a `PeelDesc` descriptor at `pPeel`. -/
wram_def l131FillPeelHead (pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut) {
  mem[pPeel + 0] := pT0; mem[pPeel + 1] := pT1; mem[pPeel + 2] := pT2; mem[pPeel + 3] := pLab
  mem[pPeel + 4] := F; mem[pPeel + 5] := pCyc; mem[pPeel + 6] := lenC; mem[pPeel + 7] := fOut
  return 0
}

def l131FillPeelHeadSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut) args =>
    ⌜args = [pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut] ∧
      pPeel + 8 < 2 ^ w ∧ pT0 < 2 ^ w ∧ pT1 < 2 ^ w ∧ pT2 < 2 ^ w ∧ pLab < 2 ^ w ∧
      F < 2 ^ w ∧ pCyc < 2 ^ w ∧ lenC < 2 ^ w ∧ fOut < 2 ^ w⌝ *
    Assn.free pPeel 8
  post := fun (pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut) args ret =>
    ⌜args = [pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut] ∧ ret = 0⌝ *
    Assn.list pPeel [pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut]

/-- Copy words `0 .. 8` from a 10-word peel-buffer record `pB10` into `pPeel[8 .. 16]`. -/
wram_def l131FillPeelTailRec (pPeel, pB10) {
  v0 := mem[pB10 + 0]; mem[pPeel + 8] := v0
  v1 := mem[pB10 + 1]; mem[pPeel + 9] := v1
  v2 := mem[pB10 + 2]; mem[pPeel + 10] := v2
  v3 := mem[pB10 + 3]; mem[pPeel + 11] := v3
  v4 := mem[pB10 + 4]; mem[pPeel + 12] := v4
  v5 := mem[pB10 + 5]; mem[pPeel + 13] := v5
  v6 := mem[pB10 + 6]; mem[pPeel + 14] := v6
  v7 := mem[pB10 + 7]; mem[pPeel + 15] := v7
  v8 := mem[pB10 + 8]; mem[pPeel + 16] := v8
  return 0
}

def l131FillPeelTailRecSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (pPeel, pB10, bs) args =>
    ⌜args = [pPeel, pB10] ∧ bs.length = 10 ∧
      pPeel + 17 < 2 ^ w ∧ pB10 + 10 < 2 ^ w⌝ *
    Assn.list pB10 bs * Assn.free (pPeel + 8) 9
  post := fun (pPeel, pB10, bs) args ret =>
    ⌜args = [pPeel, pB10] ∧ ret = 0⌝ *
    Assn.list pB10 bs * Assn.list (pPeel + 8) (bs.take 9)

/-- Bump-allocate the boundary-tracing scratch buffers and `PeelDesc` slot in `pBuf`, writing the
10-word table `[pScr4, pCR, pCC, pDV, pDE, pPos1, pPos2, pGe, pGw, pPeel1]` to `pOutA` and
returning `pBuf + l131Phase3TraceAllocASpace n h`. -/
wram_def l131Phase3TraceAllocA (n, pWD, pBuf, pOutA) {
  h := mem[pWD + 12]; h2 := h + h; h4 := h2 + h2; capC := h4 + h4; capV := n + 1
  cur := pBuf
  mem[pOutA + 0] := cur; cur := cur + 4
  mem[pOutA + 1] := cur; cur := cur + capC
  mem[pOutA + 2] := cur; cur := cur + capC
  mem[pOutA + 3] := cur; cur := cur + capV
  mem[pOutA + 4] := cur; cur := cur + capV
  mem[pOutA + 5] := cur; cur := cur + capV
  mem[pOutA + 6] := cur; cur := cur + capV
  mem[pOutA + 7] := cur; cur := cur + capV
  mem[pOutA + 8] := cur; cur := cur + capV
  mem[pOutA + 9] := cur; cur := cur + 17
  return cur
}

def l131Phase3TraceAllocASpace (n h : ℕ) : ℕ :=
  21 + 16 * h + 6 * (n + 1)

def l131Phase3TracePtrsA (n h pBuf : ℕ) : List ℕ :=
  let capC := 8 * h; let capV := n + 1
  let pCR := pBuf + 4; let pCC := pCR + capC; let pDV := pCC + capC
  let pDE := pDV + capV; let pPos1 := pDE + capV; let pPos2 := pPos1 + capV
  let pGe := pPos2 + capV; let pGw := pGe + capV; let pPeel1 := pGw + capV
  [pBuf, pCR, pCC, pDV, pDE, pPos1, pPos2, pGe, pGw, pPeel1]

def l131Phase3TraceAllocASpec (w : ℕ) : Spec (ℕ × ℕ × WallDesc × ℕ × ℕ) where
  pre := fun (n, pWD, d, pBuf, pOutA) args =>
    ⌜args = [n, pWD, pBuf, pOutA] ∧
      pWD + 13 < 2 ^ w ∧
      pBuf + l131Phase3TraceAllocASpace n d.h < 2 ^ w ∧ pOutA + 10 < 2 ^ w⌝ *
    Assn.list pWD d.words * Assn.free pOutA 10
  post := fun (n, pWD, d, pBuf, pOutA) args ret =>
    ⌜args = [n, pWD, pBuf, pOutA] ∧ ret = pBuf + l131Phase3TraceAllocASpace n d.h⌝ *
    Assn.list pWD d.words * Assn.list pOutA (l131Phase3TracePtrsA n d.h pBuf)

/-- Bump-allocate the 9 map-peeling buffer arrays in `pMid`, writing the 10-word table
`[pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext]` to `pOutB` and returning
`pMid + l131PeelBufSpace capCyc F`. Reused by both Phase 3 and Phase 4. -/
wram_def l131PeelBufAlloc (capCyc, F, pMid, pOutB) {
  cur := pMid
  mem[pOutB + 0] := cur; cur := cur + F
  mem[pOutB + 1] := cur; cur := cur + F + F
  mem[pOutB + 2] := cur; cur := cur + capCyc
  mem[pOutB + 3] := cur; cur := cur + F
  mem[pOutB + 4] := cur; cur := cur + F
  mem[pOutB + 5] := cur; cur := cur + F
  mem[pOutB + 6] := cur; cur := cur + F
  mem[pOutB + 7] := cur; cur := cur + F
  mem[pOutB + 8] := cur; cur := cur + F
  mem[pOutB + 9] := cur
  return cur
}

def l131PeelBufSpace (capCyc F : ℕ) : ℕ :=
  capCyc + 9 * F

def l131PeelBufPtrs (capCyc F pMid : ℕ) : List ℕ :=
  let pTank := pMid + F; let pCycA := pTank + (F + F); let pKept := pCycA + capCyc
  let pOTN := pKept + F; let pNT0 := pOTN + F; let pNT1 := pNT0 + F
  let pNT2 := pNT1 + F; let pNLab := pNT2 + F; let pNext := pNLab + F
  [pMid, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext]

def l131PeelBufAllocSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (capCyc, F, pMid, pOutB) args =>
    ⌜args = [capCyc, F, pMid, pOutB] ∧
      pMid + l131PeelBufSpace capCyc F < 2 ^ w ∧ pOutB + 10 < 2 ^ w⌝ *
    Assn.free pOutB 10
  post := fun (capCyc, F, pMid, pOutB) args ret =>
    ⌜args = [capCyc, F, pMid, pOutB] ∧ ret = pMid + l131PeelBufSpace capCyc F⌝ *
    Assn.list pOutB (l131PeelBufPtrs capCyc F pMid)

end

public theorem l131FillPeelHead_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillPeelHead) :
    Meets w p f ((l131FillPeelHeadSpec w).withCost fun _ _ => 120) := by
  sep_enter ⟨pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut⟩ with hpP h0 h1 h2 h3 h4 h5 h6 h7
  sep_apply (show Assn.free pPeel 8 =
      Assn.list pPeel (List.replicate 4 0) * Assn.list (pPeel + 4) (List.replicate 4 0) by
    have := free_split_p3t pPeel 4 4; simpa [Assn.free] using this)
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_apply (show Assn.list pPeel [pT0, pT1, pT2, pLab] *
      Assn.list (pPeel + 4) [F, pCyc, lenC, fOut] =
      Assn.list pPeel [pT0, pT1, pT2, pLab, F, pCyc, lenC, fOut] by
    rw [show pPeel + 4 = pPeel + ([pT0, pT1, pT2, pLab] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl)
  sep_step

public theorem l131FillPeelTailRec_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131FillPeelTailRec) :
    Meets w p f ((l131FillPeelTailRecSpec w).withCost fun _ _ => 180) := by
  sep_enter ⟨pPeel, pB10, bs⟩ with hbsL hpP hpB
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hbsL; done)
  sep_apply (show Assn.free (pPeel + 8) 9 =
      Assn.list (pPeel + 8) (List.replicate 4 0) * Assn.list (pPeel + 12) (List.replicate 5 0) by
    have := free_split_p3t (pPeel + 8) 4 5
    rw [show pPeel + 8 + 4 = pPeel + 12 by wr_omega] at this
    simpa [Assn.free] using this)
  sep_step; (try subst v0); sep_step
  sep_step; (try subst v1); sep_step
  sep_step; (try subst v2); sep_step
  sep_step; (try subst v3); sep_step
  sep_step; (try subst v4); sep_step
  sep_step; (try subst v5); sep_step
  sep_step; (try subst v6); sep_step
  sep_step; (try subst v7); sep_step
  sep_step; (try subst v8); sep_step
  sep_apply (show Assn.list (pPeel + 8) [b0, b1, b2, b3] *
      Assn.list (pPeel + 12) [b4, b5, b6, b7, b8] =
      Assn.list (pPeel + 8) ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9].take 9) by
    rw [show pPeel + 12 = (pPeel + 8) + ([b0, b1, b2, b3] : List ℕ).length by simp,
      ← Assn.list_append]; rfl)
  sep_step

public theorem l131Phase3TraceAllocA_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131Phase3TraceAllocA) :
    Meets w p f ((l131Phase3TraceAllocASpec w).withCost fun _ _ => 280) := by
  sep_enter ⟨n, pWD, d, pBuf, pOutA⟩ with hpWD hpB hpO
  wr_set capC := 8 * d.h; wr_set capV := n + 1
  have hsp : l131Phase3TraceAllocASpace n d.h =
      4 + capC + capC + capV + capV + capV + capV + capV + capV + 17 := by
    dsimp only [l131Phase3TraceAllocASpace, capC, capV]; wr_omega
  rw [hsp] at hpB
  have hwd_len : d.words.length = 13 := rfl
  have hwd_12 : d.words[12]'(by wr_omega) = d.h := rfl
  sep_apply (show Assn.free pOutA 10 =
      Assn.list pOutA (List.replicate 5 0) * Assn.list (pOutA + 5) (List.replicate 5 0) by
    have := free_split_p3t pOutA 5 5; simpa [Assn.free] using this)
  sep_step; subst h; rw [hwd_12]
  sep_step; (try subst h2); sep_step; (try subst h4)
  sep_step; subst capC_1
  rw [show d.h + d.h + (d.h + d.h) + (d.h + d.h + (d.h + d.h)) = capC by dsimp only [capC]; wr_omega]
  sep_step
  sep_step
  sep_step; sep_step
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  sep_step; sep_step; (try subst cur)
  have hjoin : Assn.list pOutA
        [pBuf, pBuf + 4, pBuf + 4 + capC, pBuf + 4 + capC + capC, pBuf + 4 + capC + capC + capV] *
      Assn.list (pOutA + 5)
        [pBuf + 4 + capC + capC + capV + capV,
         pBuf + 4 + capC + capC + capV + capV + capV,
         pBuf + 4 + capC + capC + capV + capV + capV + capV,
         pBuf + 4 + capC + capC + capV + capV + capV + capV + capV,
         pBuf + 4 + capC + capC + capV + capV + capV + capV + capV + capV] =
      Assn.list pOutA (l131Phase3TracePtrsA n d.h pBuf) := by
    rw [show pOutA + 5 = pOutA + ([pBuf, pBuf + 4, pBuf + 4 + capC, pBuf + 4 + capC + capC,
      pBuf + 4 + capC + capC + capV] : List ℕ).length from rfl, ← Assn.list_append]; rfl
  sep_apply hjoin
  sep_step

public theorem l131PeelBufAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some l131PeelBufAlloc) :
    Meets w p f ((l131PeelBufAllocSpec w).withCost fun _ _ => 260) := by
  sep_enter ⟨capCyc, F, pMid, pOutB⟩ with hpM hpO
  have hsp : l131PeelBufSpace capCyc F = F + (F + F) + capCyc + F + F + F + F + F + F := by
    dsimp only [l131PeelBufSpace]; wr_omega
  rw [hsp] at hpM
  sep_apply (show Assn.free pOutB 10 =
      Assn.list pOutB (List.replicate 5 0) * Assn.list (pOutB + 5) (List.replicate 5 0) by
    have := free_split_p3t pOutB 5 5; simpa [Assn.free] using this)
  sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step; sep_step
  sep_step
  have hjoin : Assn.list pOutB
        [pMid, pMid + F, pMid + F + F + F, pMid + F + F + F + capCyc, pMid + F + F + F + capCyc + F] *
      Assn.list (pOutB + 5)
        [pMid + F + F + F + capCyc + F + F,
         pMid + F + F + F + capCyc + F + F + F,
         pMid + F + F + F + capCyc + F + F + F + F,
         pMid + F + F + F + capCyc + F + F + F + F + F,
         pMid + F + F + F + capCyc + F + F + F + F + F + F] =
      Assn.list pOutB (l131PeelBufPtrs capCyc F pMid) := by
    rw [show pOutB + 5 = pOutB + ([pMid, pMid + F, pMid + F + F + F, pMid + F + F + F + capCyc,
      pMid + F + F + F + capCyc + F] : List ℕ).length from rfl, ← Assn.list_append]
    simp only [l131PeelBufPtrs, Nat.add_assoc]; rfl
  sep_apply hjoin
  sep_step

/-! ## 2. `l131Phase3TraceTracks` and `l131PeelRunWithFaces` -/

@[expose] public section

/-- Initialize `pScr4`, trace `Γ_e` (`ℓ = 2`) and `Γ_w` (`ℓ = σ + 5`) via `traceBndP`, and write
`[lenE, lenW]` into `pOutL`. -/
wram_def l131Phase3TraceTracks (traceBndP : ℕ) (pWD, sigma, pGTC, pTD, pOutA, pOutL) {
  pScr4 := mem[pOutA + 0]; pCR := mem[pOutA + 1]; pCC := mem[pOutA + 2]
  pDV := mem[pOutA + 3]; pDE := mem[pOutA + 4]; pPos1 := mem[pOutA + 5]
  pPos2 := mem[pOutA + 6]; pGe := mem[pOutA + 7]; pGw := mem[pOutA + 8]
  mem[pScr4 + 0] := pCR; mem[pScr4 + 1] := pCC; mem[pScr4 + 2] := pDV; mem[pScr4 + 3] := pDE
  lenE := traceBndP(pWD, 2, pGTC, pTD, pScr4, pPos1, pGe)
  lenW := traceBndP(pWD, sigma + 5, pGTC, pTD, pScr4, pPos2, pGw)
  mem[pOutL + 0] := lenE; mem[pOutL + 1] := lenW
  return 0
}

structure L131TraceTracksInput where
  (n sigma : ℕ)
  pWD : ℕ
  d : WallDesc
  gToComp : List ℕ
  pTD : ℕ
  td : TracedMapDesc
  pGTC : ℕ
  Γ_e : List (Fin td.M_fin.F)
  Γ_w : List (Fin td.M_fin.F)

def l131Phase3TraceTracksSpec (w : ℕ) : Spec (L131TraceTracksInput × ℕ × ℕ × ℕ) where
  pre := fun (s, pBuf, pOutA, pOutL) args =>
    let capC := 8 * s.d.h; let capV := s.n + 1
    let pScr4 := pBuf; let pCR := pScr4 + 4; let pCC := pCR + capC; let pDV := pCC + capC
    let pDE := pDV + capV; let pPos1 := pDE + capV; let pPos2 := pPos1 + capV
    let pGe := pPos2 + capV; let pGw := pGe + capV
    let nC := s.td.cells.length
    ⌜args = [s.pWD, s.sigma, s.pGTC, s.pTD, pOutA, pOutL] ∧
      s.d.Fits w ∧ s.pWD + 13 < 2 ^ w ∧
      s.td.Fits w ∧ s.pTD + 6 < 2 ^ w ∧
      2 * (s.sigma + 5) + 2 < s.d.h ∧
      (∀ ell ∈ [2, s.sigma + 5],
        let cs := layerCoords s.d.h ell
        WallCoordCycleValid s.d.gHV s.d.gHE s.d.gVV s.d.gVE s.gToComp s.d.Q s.d.rInt s.d.jInt
          (cs.map Prod.fst) (cs.map Prod.snd) ∧
        (layerRawEs s.d s.gToComp ell).length ≤ s.n ∧
        (∀ v ∈ layerRawVs s.d ell, v < s.td.isNode.length) ∧
        (∀ e ∈ layerRawEs s.d s.gToComp ell, e < s.td.eToC.length ∧ s.td.eToC.getD e 0 < nC ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 2 →
            s.td.base (s.td.eToC.getD e 0) + 4 ≤ s.td.M_fin.F) ∧
          ((s.td.cells[s.td.eToC.getD e 0]?.map (fun c => c.ports.length)).getD 0 = 3 →
            s.td.base (s.td.eToC.getD e 0) + 12 ≤ s.td.M_fin.F))) ∧
      layerTrackFlags s.d s.gToComp s.td 2 = s.Γ_e.map Fin.val ∧
      layerTrackFlags s.d s.gToComp s.td (s.sigma + 5) = s.Γ_w.map Fin.val ∧
      (layerTrackPos s.d s.td 2).length = s.Γ_e.length ∧
      (layerTrackPos s.d s.td (s.sigma + 5)).length = s.Γ_w.length ∧
      s.pGTC + s.gToComp.length < 2 ^ w ∧ pOutA + 10 < 2 ^ w ∧ pOutL + 2 < 2 ^ w ∧
      pBuf + l131Phase3TraceAllocASpace s.n s.d.h < 2 ^ w⌝ *
    s.d.assn s.pWD * s.td.assn s.pTD * Assn.list s.pGTC s.gToComp *
    Assn.list pOutA (l131Phase3TracePtrsA s.n s.d.h pBuf) * Assn.free pOutL 2 *
    Assn.free pScr4 4 * Assn.free pCR capC * Assn.free pCC capC *
    Assn.free pDV capV * Assn.free pDE capV * Assn.free pPos1 capV * Assn.free pPos2 capV *
    Assn.free pGe capV * Assn.free pGw capV
  post := fun (s, pBuf, pOutA, pOutL) args ret =>
    let capC := 8 * s.d.h; let capV := s.n + 1
    let pScr4 := pBuf; let pCR := pScr4 + 4; let pCC := pCR + capC; let pDV := pCC + capC
    let pDE := pDV + capV; let pPos1 := pDE + capV; let pPos2 := pPos1 + capV
    let pGe := pPos2 + capV; let pGw := pGe + capV
    ⌜args = [s.pWD, s.sigma, s.pGTC, s.pTD, pOutA, pOutL] ∧ ret = 0⌝ *
    s.d.assn s.pWD * s.td.assn s.pTD * Assn.list s.pGTC s.gToComp *
    Assn.list pOutA (l131Phase3TracePtrsA s.n s.d.h pBuf) *
    Assn.list pOutL [s.Γ_e.length, s.Γ_w.length] *
    Assn.list pScr4 [pCR, pCC, pDV, pDE] *
    Assn.free pCR capC * Assn.free pCC capC * Assn.free pDV capV * Assn.free pDE capV *
    Assn.block pPos1 capV * Assn.block pPos2 capV *
    Assn.list pGe (s.Γ_e.map Fin.val) * Assn.free (pGe + s.Γ_e.length) (capV - s.Γ_e.length) *
    Assn.list pGw (s.Γ_w.map Fin.val) * Assn.free (pGw + s.Γ_w.length) (capV - s.Γ_w.length)

def l131Phase3TraceTracksCost (h n : ℕ) : ℕ :=
  traceBoundaryTrackCost h n + traceBoundaryTrackCost h n + 260

/-- Fill the 17-word `PeelDesc` at `pPeel` from `pM5 = [pT0, pT1, pT2, pLab, F]` and `pOutB`,
run `peelDescP`, read `fCyc := otn[t2[C'[0]]]` and `fSid := otn[fSide]`, write `[F', fCyc, fSid]`
to `pOutF`, and return `F'`. Reused by both Phase 3 and Phase 4. -/
wram_def l131PeelRunWithFaces (fillHeadP fillTailRecP peelDescP : ℕ)
    (pM5, pCyc, lenC, fSide, pPeel, pOutB, pOutF) {
  pT0 := mem[pM5 + 0]; pT1 := mem[pM5 + 1]; pT2 := mem[pM5 + 2]
  pLab := mem[pM5 + 3]; F := mem[pM5 + 4]
  tmp := fillHeadP(pPeel, pT0, pT1, pT2, pLab, F, pCyc, lenC, fSide)
  tmp := fillTailRecP(pPeel, pOutB)
  fNew := peelDescP(pPeel)
  pCycA := mem[pOutB + 2]; pOTN := mem[pOutB + 4]
  c0 := mem[pCycA + 0]; t2c0 := mem[pT2 + c0]
  fCyc := mem[pOTN + t2c0]; fSid := mem[pOTN + fSide]
  mem[pOutF + 0] := fNew; mem[pOutF + 1] := fCyc; mem[pOutF + 2] := fSid
  return fNew
}

structure L131PeelRunInput where
  M : NodeMap
  C : List (Fin M.F)
  f_side : Fin M.F
  (pT0 pT1 pT2 pLab pCyc pPeel : ℕ)
  (pMid capCyc : ℕ)

def l131PeelRunWithFacesSpec (w : ℕ) : Spec (L131PeelRunInput × ℕ × ℕ × ℕ) where
  pre := fun (u, pM5, pOutB, pOutF) args =>
    let F := u.M.F
    let pOnC := u.pMid; let pTank := pOnC + F; let pCycA := pTank + (F + F)
    let pKept := pCycA + u.capCyc; let pOTN := pKept + F; let pNT0 := pOTN + F
    let pNT1 := pNT0 + F; let pNT2 := pNT1 + F; let pNLab := pNT2 + F
    ⌜args = [pM5, u.pCyc, u.C.length, u.f_side.1, u.pPeel, pOutB, pOutF] ∧
      u.M.IsValid ∧ u.M.eulerChar = 2 ∧ u.M.toMap.IsCycle u.C ∧
      u.C.length ≤ u.capCyc ∧
      pM5 + 5 < 2 ^ w ∧ u.pPeel + 17 < 2 ^ w ∧ pOutB + 10 < 2 ^ w ∧ pOutF + 3 < 2 ^ w ∧
      u.pT0 + F < 2 ^ w ∧ u.pT1 + F < 2 ^ w ∧ u.pT2 + F < 2 ^ w ∧ u.pLab + F < 2 ^ w ∧
      u.pCyc + u.C.length < 2 ^ w ∧ u.pMid + l131PeelBufSpace u.capCyc F < 2 ^ w⌝ *
    Assn.list pM5 [u.pT0, u.pT1, u.pT2, u.pLab, F] *
    Assn.list pOutB (l131PeelBufPtrs u.capCyc F u.pMid) *
    Assn.free u.pPeel 17 * Assn.free pOutF 3 *
    Assn.list u.pT0 (mapT0Table u.M.toMap) * Assn.list u.pT1 (mapT1Table u.M.toMap) *
    Assn.list u.pT2 (mapT2Table u.M.toMap) * Assn.list u.pLab (nodeMapLabTable u.M) *
    Assn.list u.pCyc (u.C.map Fin.val) *
    Assn.free pOnC F * Assn.free pTank (F + F) * Assn.free pCycA u.capCyc *
    Assn.free pKept F * Assn.free pOTN F *
    Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F
  post := fun (u, pM5, pOutB, pOutF) args ret =>
    let F := u.M.F
    let C' := u.M.toMap.alignCycleToSide u.C u.f_side
    let pOnC := u.pMid; let pTank := pOnC + F; let pCycA := pTank + (F + F)
    let pKept := pCycA + u.capCyc; let pOTN := pKept + F; let pNT0 := pOTN + F
    let pNT1 := pNT0 + F; let pNT2 := pNT1 + F; let pNLab := pNT2 + F
    ⨆ (side : List ℕ),
      let kept := keptFlagsBySide u.M.toMap side
      let M' := concretePeelMap u.M C' kept
      let fCyc := (oldToNewTable u.M.toMap side).getD (u.M.t2 (C'.getD 0 u.f_side)).1 0
      let fSid := (oldToNewTable u.M.toMap side).getD u.f_side.1 0
      ⌜args = [pM5, u.pCyc, u.C.length, u.f_side.1, u.pPeel, pOutB, pOutF] ∧ ret = M'.F ∧
        side.length = F ∧
        (∀ z : Fin F, side.getD z.1 0 = 1 ↔ u.M.toMap.SameFaceSide u.C u.f_side z) ∧
        (∀ z < F, side.getD z 0 = 0 ∨ side.getD z 0 = 1)⌝ *
      Assn.list pM5 [u.pT0, u.pT1, u.pT2, u.pLab, F] *
      Assn.list pOutB (l131PeelBufPtrs u.capCyc F u.pMid) *
      Assn.list pOutF [M'.F, fCyc, fSid] *
      Assn.list u.pT0 (mapT0Table u.M.toMap) * Assn.list u.pT1 (mapT1Table u.M.toMap) *
      Assn.list u.pT2 (mapT2Table u.M.toMap) * Assn.list u.pLab (nodeMapLabTable u.M) *
      Assn.list u.pCyc (u.C.map Fin.val) *
      Assn.block u.pPeel 17 * Assn.block pOnC F * Assn.block (pTank + F) F *
      Assn.block pCycA u.capCyc * Assn.block pKept F *
      Assn.list pTank side * Assn.list pOTN (oldToNewTable u.M.toMap side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabTable M') * Assn.free (pNLab + M'.F) (F - M'.F)

def l131PeelRunWithFacesCost (F lenC : ℕ) : ℕ :=
  peelFromDescCost F lenC + 2 * F + 520

end

public theorem l131Phase3TraceTracks_meets {w : ℕ} {p : Program} {f traceBndP : ℕ}
    (hp : p.procs[f]? = some (l131Phase3TraceTracks traceBndP))
    (hTB : Meets w p traceBndP ((traceBoundaryTrackSpec w).withCost fun s _ =>
      traceBoundaryTrackCost s.d.h (layerRawEs s.d s.gToComp s.ell).length)) :
    Meets w p f ((l131Phase3TraceTracksSpec w).withCost fun (s, _, _, _) _ =>
      l131Phase3TraceTracksCost s.d.h s.n) := by
  sep_enter ⟨s, pBuf, pOutA, pOutL⟩ with hFits hpWD htdFits hpTD hsh hEll htr2 htrW hps2 hpsW
    hpGTC hpOA hpOL hpB
  wr_set capC := 8 * s.d.h; wr_set capV := s.n + 1
  wr_set pScr4 := pBuf; wr_set pCR := pScr4 + 4; wr_set pCC := pCR + capC; wr_set pDV := pCC + capC
  wr_set pDE := pDV + capV; wr_set pPos1 := pDE + capV; wr_set pPos2 := pPos1 + capV
  wr_set pGe := pPos2 + capV; wr_set pGw := pGe + capV; wr_set pPeel1 := pGw + capV
  have hsp_eq : pPeel1 + 17 = pBuf + l131Phase3TraceAllocASpace s.n s.d.h := by
    dsimp only [pPeel1, pGw, pGe, pPos2, pPos1, pDE, pDV, pCC, pCR, pScr4,
      l131Phase3TraceAllocASpace, capC, capV]; wr_omega
  have hOA : l131Phase3TracePtrsA s.n s.d.h pBuf =
      [pScr4, pCR, pCC, pDV, pDE, pPos1, pPos2, pGe, pGw, pPeel1] := rfl
  sep_apply (congrArg (Assn.list pOutA) hOA)
  sep_apply (show Assn.free pScr4 4 = Assn.list pScr4 (List.replicate 4 0) from rfl)
  sep_apply (show Assn.free pOutL 2 = Assn.list pOutL (List.replicate 2 0) from rfl)
  sep_step; (try subst pScr4_1); sep_step; (try subst pCR_1); sep_step; (try subst pCC_1)
  sep_step; (try subst pDV_1); sep_step; (try subst pDE_1); sep_step; (try subst pPos1_1)
  sep_step; (try subst pPos2_1); sep_step; (try subst pGe_1); sep_step; (try subst pGw_1)
  sep_step; sep_step; sep_step; sep_step
  obtain ⟨hE2_val, hE2_len, hE2_v, hE2_e⟩ := hEll 2 (by simp)
  obtain ⟨hEW_val, hEW_len, hEW_v, hEW_e⟩ := hEll (s.sigma + 5) (by simp)
  sep_step from (⟨s.pWD, s.d, 2, s.gToComp, s.pTD, s.td, pCR, pCC, pDV, pDE, capC, capV⟩ : TraceBoundaryInput)
  (try subst lenE); rw [htr2, hps2]
  sep_step from (⟨s.pWD, s.d, s.sigma + 5, s.gToComp, s.pTD, s.td, pCR, pCC, pDV, pDE, capC, capV⟩ : TraceBoundaryInput)
  (try subst lenW); rw [htrW, hpsW]
  sep_step; sep_step
  sep_apply (congrArg (Assn.list pOutA) hOA.symm)
  sep_step
  · dsimp only [l131Phase3TraceTracksCost, traceBoundaryTrackCost, traceFromWallDescCost,
      traceWallCoordCycleCost, traceGndFromDescCost, traceGroundedCycleCost,
      collectNodePositionsCost, traceGroundedStepCost, lookupChordCost, zeroFourCost]
    wr_omega

public theorem l131PeelRunWithFaces_meets {w : ℕ} {p : Program} {f fillHeadP fillTailRecP peelDescP : ℕ}
    (hp : p.procs[f]? = some (l131PeelRunWithFaces fillHeadP fillTailRecP peelDescP))
    (hFH : Meets w p fillHeadP ((l131FillPeelHeadSpec w).withCost fun _ _ => 120))
    (hFT : Meets w p fillTailRecP ((l131FillPeelTailRecSpec w).withCost fun _ _ => 180))
    (hPl : Meets w p peelDescP ((peelFromDescSpec w).withCost fun x _ =>
      peelFromDescCost x.2.s.M.F x.2.s.C.length)) :
    Meets w p f ((l131PeelRunWithFacesSpec w).withCost fun (u, _, _, _) _ =>
      l131PeelRunWithFacesCost u.M.F u.C.length) := by
  sep_enter ⟨u, pM5, pOutB, pOutF⟩ with hMv hMχ hCyc hCle hpM5 hpP hpOB hpOF hpT0 hpT1 hpT2 hpLab hpCyc hpMid
  wr_set F := u.M.F
  wr_set pOnC := u.pMid; wr_set pTank := pOnC + F; wr_set pCycA := pTank + (F + F)
  wr_set pKept := pCycA + u.capCyc; wr_set pOTN := pKept + F; wr_set pNT0 := pOTN + F
  wr_set pNT1 := pNT0 + F; wr_set pNT2 := pNT1 + F; wr_set pNLab := pNT2 + F; wr_set pNext := pNLab + F
  have hsp_eq : pNext = u.pMid + l131PeelBufSpace u.capCyc F := by
    dsimp only [pNext, pNLab, pNT2, pNT1, pNT0, pOTN, pKept, pCycA, pTank, pOnC, l131PeelBufSpace]; wr_omega
  have hOB : l131PeelBufPtrs u.capCyc F u.pMid =
      [pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext] := rfl
  sep_apply (congrArg (Assn.list pOutB) hOB)
  sep_apply (show Assn.free u.pPeel 17 = Assn.free u.pPeel 8 * Assn.free (u.pPeel + 8) 9 by
    simpa using free_split_p3t u.pPeel 8 9)
  sep_apply (show Assn.free pOutF 3 = Assn.list pOutF (List.replicate 3 0) from rfl)
  sep_step; (try subst pT0); sep_step; (try subst pT1); sep_step; (try subst pT2)
  sep_step; (try subst pLab); sep_step; (try subst F_1)
  have hfSide_lt : u.f_side.1 < 2 ^ w := by have := u.f_side.2; wr_omega
  sep_step from (u.pPeel, u.pT0, u.pT1, u.pT2, u.pLab, F, u.pCyc, u.C.length, u.f_side.1)
  sep_step from (u.pPeel, pOutB, [pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext])
  let pd : PeelDesc := ⟨u.pT0, u.pT1, u.pT2, u.pLab, u.pCyc, pOnC, pTank, pCycA, pKept, pOTN,
    pNT0, pNT1, pNT2, pNLab, ⟨u.M, u.C, u.f_side, 0⟩⟩
  sep_apply (show Assn.list u.pPeel [u.pT0, u.pT1, u.pT2, u.pLab, F, u.pCyc, u.C.length, u.f_side.1] *
      Assn.list (u.pPeel + 8) ([pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext].take 9) =
      Assn.list u.pPeel pd.words by
    rw [show u.pPeel + 8 = u.pPeel + ([u.pT0, u.pT1, u.pT2, u.pLab, F, u.pCyc, u.C.length, u.f_side.1] : List ℕ).length from rfl,
      ← Assn.list_append]; rfl)
  sep_apply (show Assn.free pCycA u.capCyc =
      Assn.free pCycA u.C.length * Assn.free (pCycA + u.C.length) (u.capCyc - u.C.length) by
    rw [← free_split_p3t, Nat.add_sub_of_le hCle])
  apply p3_pull_free_to_tank (a := pTank) (n := F + F)
  sep_apply (show Assn.tank pTank (F + F) = Assn.tank pTank (F + F + 0) by simp)
  have hpreP : Assn.list u.pPeel pd.words *
      Assn.list u.pT0 (mapT0Table u.M.toMap) * Assn.list u.pT1 (mapT1Table u.M.toMap) *
      Assn.list u.pT2 (mapT2Table u.M.toMap) * Assn.list u.pLab (nodeMapLabTable u.M) *
      Assn.list u.pCyc (u.C.map Fin.val) * Assn.free pOnC F * Assn.tank pTank (F + F + 0) *
      Assn.free pCycA u.C.length * Assn.free pKept F * Assn.free pOTN F *
      Assn.free pNT0 F * Assn.free pNT1 F * Assn.free pNT2 F * Assn.free pNLab F = pd.preAssn u.pPeel := by
    simp only [pd, PeelDesc.preAssn, F, mul_assoc]
  sep_apply hpreP
  have hpdFits : pd.Fits w := by
    refine ⟨hMv, hMχ, hCyc, hpT0, hpT1, hpT2, hpLab, hpCyc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only [pd, pOnC, pTank, pCycA, pKept, pOTN, pNT0, pNT1, pNT2, pNLab, pNext,
        l131PeelBufSpace, F] at hpMid ⊢
      wr_omega
  sep_step from (u.pPeel, pd)
  (try subst fNew)
  dsimp only [pd] at h_1 h_2 h_3
  let C' := u.M.toMap.alignCycleToSide u.C u.f_side
  let kept := keptFlagsBySide u.M.toMap side
  let M' := concretePeelMap u.M C' kept
  have hpostP : pd.postAssn u.pPeel side =
      Assn.list u.pPeel pd.words *
      Assn.list u.pT0 (mapT0Table u.M.toMap) * Assn.list u.pT1 (mapT1Table u.M.toMap) *
      Assn.list u.pT2 (mapT2Table u.M.toMap) * Assn.list u.pLab (nodeMapLabTable u.M) *
      Assn.list u.pCyc (u.C.map Fin.val) * Assn.list pOnC (cycleMarkArray u.M.toMap u.C) *
      Assn.list pTank side * Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) 0 *
      Assn.list pCycA (C'.map Fin.val) *
      Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) *
      Assn.list pOTN (oldToNewTable u.M.toMap side) *
      Assn.list pNT0 (mapT0Table M'.toMap) * Assn.free (pNT0 + M'.F) (F - M'.F) *
      Assn.list pNT1 (mapT1Table M'.toMap) * Assn.free (pNT1 + M'.F) (F - M'.F) *
      Assn.list pNT2 (mapT2Table M'.toMap) * Assn.free (pNT2 + M'.F) (F - M'.F) *
      Assn.list pNLab (nodeMapLabTable M') * Assn.free (pNLab + M'.F) (F - M'.F) := by
    simp only [pd, PeelDesc.postAssn, C', kept, M', F, mul_assoc]
  sep_apply hpostP
  have hC'_pos : 0 < C'.length := by rw [Map.alignCycleToSide_length]; exact hCyc.1
  have hc0_g : (C'.map Fin.val)[0]'(by simp [hC'_pos]) = (C'.getD 0 u.f_side).1 := by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hC'_pos]
  have ht2L : (mapT2Table u.M.toMap).length = F := mapT2Table_length u.M.toMap
  have hc0_lt : (C'.getD 0 u.f_side).1 < (mapT2Table u.M.toMap).length := by
    rw [ht2L]; exact (C'.getD 0 u.f_side).2
  have ht2_g : (mapT2Table u.M.toMap)[(C'.getD 0 u.f_side).1]'hc0_lt =
      (u.M.t2 (C'.getD 0 u.f_side)).1 := by simp [mapT2Table]
  have hotnL : (oldToNewTable u.M.toMap side).length = F := oldToNewPrefix_length u.M.toMap side F
  have ht2_lt : (u.M.t2 (C'.getD 0 u.f_side)).1 < (oldToNewTable u.M.toMap side).length := by
    rw [hotnL]; exact (u.M.t2 _).2
  have hfs_lt : u.f_side.1 < (oldToNewTable u.M.toMap side).length := by
    rw [hotnL]; exact u.f_side.2
  have hfc_g : (oldToNewTable u.M.toMap side)[(u.M.t2 (C'.getD 0 u.f_side)).1]'ht2_lt =
      (oldToNewTable u.M.toMap side).getD (u.M.t2 (C'.getD 0 u.f_side)).1 0 :=
    (List.getD_eq_getElem _ _ ht2_lt).symm
  have hfs_g : (oldToNewTable u.M.toMap side)[u.f_side.1]'hfs_lt =
      (oldToNewTable u.M.toMap side).getD u.f_side.1 0 :=
    (List.getD_eq_getElem _ _ hfs_lt).symm
  sep_step; (try subst pCycA_1); sep_step; (try subst pOTN_1)
  sep_step; subst c0; rw [hc0_g]
  sep_step; subst t2c0; rw [ht2_g]
  sep_step; subst fCyc; rw [hfc_g]
  sep_step; subst fSid; rw [hfs_g]
  sep_step; sep_step; sep_step
  sep_apply (congrArg (Assn.list pOutB) hOB.symm)
  sep_apply (show Assn.block (pTank + F) F * Assn.tank (pTank + (F + F)) 0 =
      Assn.block (pTank + F) F by simp [Assn.tank, Assn.free])
  have hM'_le : M'.F ≤ F := by
    change ((List.finRange F).filter _).length ≤ F
    exact le_trans (List.length_filter_le _ _) (by simp)
  sep_apply (Assn.list_le_block (a := u.pPeel) (n := 17) (by simp [pd, PeelDesc.words]))
  sep_apply (Assn.list_le_block (a := pOnC) (n := F) (by simp [cycleMarkArray, F]))
  sep_apply (show Assn.list pCycA (C'.map Fin.val) * Assn.free (pCycA + u.C.length) (u.capCyc - u.C.length) ≤
      Assn.block pCycA u.capCyc by
    have hcl : (C'.map Fin.val).length = u.C.length := by simp [C', Map.alignCycleToSide_length]
    rw [show pCycA + u.C.length = pCycA + (C'.map Fin.val).length by rw [hcl], Assn.free, ← Assn.list_append]
    exact Assn.list_le_block (by simp [hcl]; wr_omega))
  sep_apply (show Assn.list pKept (kept.map Fin.val) * Assn.free (pKept + M'.F) (F - M'.F) ≤
      Assn.block pKept F by
    have hkl : (kept.map Fin.val).length = M'.F := by simp [M', concretePeelMap]
    rw [show pKept + M'.F = pKept + (kept.map Fin.val).length by rw [hkl], Assn.free, ← Assn.list_append]
    exact Assn.list_le_block (by simp [hkl]; wr_omega))
  dsimp only [l131PeelRunWithFacesCost, pd, F]
  sep_step

end MinorDecomp.Wall
