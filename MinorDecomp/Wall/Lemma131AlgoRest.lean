module

public import MinorDecomp.Wall.Lemma131AlgoTail
import MinorDecomp.Wram.FastArithHook

/-!
# The top of the program of Lemma 13.1: stages 2 to 4C

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
runs Claim 13.A, then stages 2 to 4C. This file runs stages 2 and 3A, then `l131TopTail`
(`Lemma131AlgoTail.lean`), all in one free region (`l131TopRest`).

The input is the input of stage 2 (`L131Stage2Input`), with the facts its pre asks
(`L131S2Facts`). The memory is given at the largest sizes, as in `l131TailSpace`: the traced map of
stage 3A has at most `4 rLen` flags.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- Run stages 2 and 3A, then stages 3B to 4C (`l131TopTail`), and return the end of the memory
that stage 4C used. -/
wram_def l131TopRest (s2P s3AP tailP : ℕ) (pIn, pW0, pCAHp, pOutTbl, pS2, hp) {
  pS3A := s2P(pIn, pW0, pCAHp, pOutTbl, pS2)
  pS3B := s3AP(pS2, pS3A)
  vEnd := tailP(pCAHp, pS2, pS3A, pS3B, hp)
  return vEnd
}

/-- The input of `l131TopRest`: the input of stage 2, the `23` words of the header at `hp`, the
input wall `W` with the rows of the chosen subwall inside its rows, and the end `E` of the free
region. -/
structure L131RestIn where
  /-- The input of stage 2. -/
  u : L131Stage2Input
  /-- The `23` words of the header. -/
  hp : ℕ
  /-- The height of the input wall. -/
  hW : ℕ
  /-- The input wall. -/
  W : Wall u.G hW hW
  /-- The rows of the chosen subwall fit in `W`. -/
  hr0_le : claim13AR0 u.p (6 * u.σ + 21) u.a₀.1 + 2 + (6 * u.σ + 21) ≤ hW
  /-- Row `i` of the chosen subwall lies in row `r₀ + i` of `W`. -/
  hr0_sub : ∀ i < 6 * u.σ + 21,
    (candSubwallInterior (by have := u.hσ; wr_omega : 3 ≤ 6 * u.σ + 21) u.W₀ u.a₀).rowVerts i ⊆
      W.rowVerts (claim13AR0 u.p (6 * u.σ + 21) u.a₀.1 + 2 + i)
  /-- The end of the free region. -/
  E : ℕ

/-- The facts of the pre of stage 2 (`l131Stage2Spec`), other than the bound of its memory. -/
def L131S2Facts (w : ℕ) (u : L131Stage2Input) : Prop :=
  let Q := wallStateHeight u.p u.σ; let h := 6 * u.σ + 21
  let rLen := u.s₀.R.encode.length; let oeLen := u.origE.length
  1 < 2 ^ w ∧
  u.inW.length = 20 ∧ u.inW.getD 0 0 = u.pG ∧ u.inW.getD 2 0 = u.σ ∧ u.inW.getD 4 0 = Q ∧
  4 ≤ u.outTbl.length ∧
  u.outTbl.getD 1 0 = claim13AR0 u.p h u.a₀.1 + 2 ∧
  u.outTbl.getD 2 0 = claim13AJ0 u.p h + 2 ∧
  u.outTbl.getD 3 0 = u.s₀.slotPtr ∧
  u.zCnt ≤ u.zList.length ∧ (∀ t < u.zCnt, u.zList.getD t 0 < u.G.n) ∧
  u.mz.length = u.G.n ∧ (∀ v < u.G.n, u.mz.getD v 0 ≠ 0 ↔ v ∈ u.Z) ∧
  u.d.Fits w ∧
  u.pIn + 20 < 2 ^ w ∧ u.pW0 + 10 < 2 ^ w ∧ u.pCAHp + 5 < 2 ^ w ∧
  u.pOutTbl + u.outTbl.length < 2 ^ w ∧
  u.s₀.slotPtr + 7 < 2 ^ w ∧ u.s₀.outPtr + rLen < 2 ^ w ∧
  u.s₀.ovPtr + u.origV.length < 2 ^ w ∧ u.s₀.oePtr + oeLen < 2 ^ w ∧
  u.pG + u.G.encode.length < 2 ^ w ∧ u.pZList + u.zList.length < 2 ^ w ∧
  u.pMz + u.G.n < 2 ^ w

/-- The memory of stages 2 to 4C, at the largest sizes. -/
def l131RestSpace (u : L131Stage2Input) : ℕ :=
  let rLen := u.s₀.R.encode.length
  l131Stage2Space u.G.n u.G.m u.origE.length rLen u.s₀.R.cells.length +
  l131Stage3ASpace u.G.n (6 * u.σ + 21) (4 * rLen) + l131TailSpace u

/-- The time of stages 2 to 4C, at the largest sizes. -/
def l131RestCost (u : L131Stage2Input) : ℕ :=
  l131Stage2Cost u.zCnt u.G.m u.origE.length u.s₀.R.map.F u.s₀.R.encode.length
    u.s₀.R.cells.length +
  l131Stage3ACost (6 * u.σ + 21) u.G.n u.M_fin.F u.G.n + l131TailCost u + 100

/-- Word-RAM specification of `l131TopRest`.

* **Arguments:** `[pIn, pW0, pCAHp, pOutTbl, pBuf, hp]`.
* **Precondition:** the input of stage 2 and the facts of its pre; the apex set has `zCnt`
  elements, the first `zCnt` words of `zList`; the traced map of stage 3A has at most `4 rLen`
  flags; `23` free words at `hp`; and the free region from `pBuf` to `E`, which holds
  `l131RestSpace`.
* **Postcondition:** the output of stage 4C (`l131OutAssn`, `L131OutFacts`) for outputs `o` of stage
  3A and `o4` of stage 4A; the returned end is at most `pBuf + l131RestSpace`, and the region from
  it to `E` stays free. -/
def l131RestSpec (w : ℕ) : Spec L131RestIn where
  pre := fun x args =>
    let u := x.u
    let Q := wallStateHeight u.p u.σ
    ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf, x.hp] ∧ L131S2Facts w u ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.M_fin.F ≤ 4 * u.s₀.R.encode.length ∧
      u.d.rInt + 4 * u.σ + 11 < 2 ^ w ∧ 2 * u.σ + 14 < 2 ^ w ∧
      u.pBuf + l131RestSpace u ≤ x.E ∧ x.E < 2 ^ w ∧ x.hp + 23 < 2 ^ w⌝ *
    Assn.list u.pIn u.inW *
    Assn.list u.pW0 [u.dOH, u.dVH, u.dOHE, u.dHE, u.dOV, u.dVV, u.dOVE, u.dVE, u.dBT, u.pBufCA] *
    Assn.list u.pOutTbl u.outTbl *
    Assn.list u.pG u.G.encode * Assn.list u.pZList u.zList * Assn.list u.pMz u.mz *
    (u.pCAHp ↦ u.zCnt) * (u.pCAHp + 1 ↦ u.pZList) * (u.pCAHp + 2 ↦ u.pMz) *
    wallReadAssn u.dOH u.dVH u.dOHE u.dHE u.dOV u.dVV u.dOVE u.dVE u.dBT Q
      (wallHorizVerts u.W₀) (wallHorizEdges u.W₀) (wallVertVerts u.W₀) (wallVertEdges u.W₀)
      (wallBranchTable u.W₀) *
    flatRenditionAssn (deleteVertsGraph u.G u.Z) u.s₀ *
    Assn.free x.hp 23 * Assn.free u.pBuf (x.E - u.pBuf)
  post := fun x args ret =>
    let u := x.u
    ⨆ (o : L131Stage3AOut u) (pS3A : ℕ) (pS3B : ℕ) (o4 : L131Stage4AOut ⟨u, o, pS3A, pS3B⟩)
      (C_work : Fin u.σ → Cycle) (P_work : Fin u.σ → Path)
      (rows : Fin (3 * u.σ + 4) → Fin x.hW)
      (pRsph : ℕ) (pGws : ℕ) (pSwork : ℕ) (pRwork : ℕ) (pVsW : ℕ) (pEW : ℕ) (pCwork : ℕ)
      (pPwork : ℕ) (pRows : ℕ),
      ⌜args = [u.pIn, u.pW0, u.pCAHp, u.pOutTbl, u.pBuf, x.hp] ∧
        ret ≤ u.pBuf + l131RestSpace u ∧
        L131OutFacts ⟨u, o, pS3A, pS3B⟩ o4 x.W C_work P_work rows pRsph pGws pSwork pRwork pVsW
          pEW pCwork pPwork pRows ret⌝ *
      l131OutAssn ⟨u, o, pS3A, pS3B⟩ o4 x.hp C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW
        pCwork pPwork pRows *
      Assn.free ret (x.E - ret)

end

/-- The memory of stage 3A grows with the number of flags of its traced map. -/
public lemma l131Stage3ASpace_mono {n h F F' : ℕ} (hF : F ≤ F') :
    l131Stage3ASpace n h F ≤ l131Stage3ASpace n h F' := by
  unfold l131Stage3ASpace l131RunPhase3Peel1Space l131PeelBufSpace; wr_omega

private lemma c1r_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

public theorem l131TopRest_meets {w : ℕ} {p : Program} {f s2P s3AP tailP : ℕ}
    (hp : p.procs[f]? = some (l131TopRest s2P s3AP tailP))
    (h2 : Meets w p s2P ((l131Stage2Spec w).withCost fun u _ =>
      l131Stage2Cost u.zCnt u.G.m u.origE.length u.s₀.R.map.F u.s₀.R.encode.length
        u.s₀.R.cells.length))
    (h3A : Meets w p s3AP ((l131Stage3ASpec w).withCost fun (u, _) _ =>
      l131Stage3ACost (6 * u.σ + 21) u.G.n u.M_fin.F u.G.n))
    (hTail : Meets w p tailP ((l131TailSpec w).withCost fun x _ => l131TailCost x.s.u)) :
    Meets w p f ((l131RestSpec w).withCost fun x _ => l131RestCost x.u) := by
  sep_enter x with hFacts hZcard hZmem hZinj hMF hrInt hsig hRS hE hhp
  rcases x with ⟨u, hp, hW, W, hr0_le, hr0_sub, E⟩
  dsimp only at hFacts hZcard hZmem hZinj hMF hrInt hsig hRS hE hhp ⊢
  obtain ⟨hw1, hinL, hin0, hin2, hin4, hotL, hot1, hot2, hot3, hzLe, hzLt, hmzL, hmzIff, hdFits,
    hpIn, hpW0, hpCA, hpOT, hpSl, hpOut, hpOV, hpOE, hpG, hpZ, hpMz⟩ := hFacts
  apply c1r_hide_post; intro Q' hQ'
  have hS3A := l131Stage3ASpace_mono (n := u.G.n) (h := 6 * u.σ + 21) hMF
  unfold l131RestSpace at hRS
  dsimp only at hRS
  sep_apply (c1_free_cut u.pBuf (l131Stage2Space u.G.n u.G.m u.origE.length u.s₀.R.encode.length
    u.s₀.R.cells.length) E (by wr_omega))
  sep_apply (c1_free_cut (u.pBuf + l131Stage2Space u.G.n u.G.m u.origE.length u.s₀.R.encode.length
    u.s₀.R.cells.length) (l131Stage3ASpace u.G.n (6 * u.σ + 21) u.M_fin.F) E (by wr_omega))
  have hb2 : u.pBuf + l131Stage2Space u.G.n u.G.m u.origE.length u.s₀.R.encode.length
      u.s₀.R.cells.length < 2 ^ w := by wr_omega
  sep_step from u
  rw [← hpS3A]
  have hb3A : pS3A + l131Stage3ASpace u.G.n (6 * u.σ + 21) u.M_fin.F < 2 ^ w := by wr_omega
  sep_step from (u, pS3A)
  have hTF : l131Stage3ASpace u.G.n (6 * u.σ + 21) o.T.map.F =
      l131Stage3ASpace u.G.n (6 * u.σ + 21) u.M_fin.F := by rw [o.hT_map]
  rw [hTF] at hpS3B
  rw [← hpS3B]
  have hbT : pS3A + l131Stage3ASpace u.G.n (6 * u.σ + 21) o.T.map.F < 2 ^ w := by wr_omega
  have hbT2 : pS3B + l131TailSpace u ≤ E := by wr_omega
  sep_step from (⟨⟨u, o, pS3A, pS3B⟩, hp, hW, W, hr0_le, hr0_sub, E⟩ : L131TailIn)
  have hret : vEnd ≤ u.pBuf + l131RestSpace u := by unfold l131RestSpace; dsimp only; wr_omega
  clear hRS hS3A hTF
  subst hQ'
  sep_step
  unfold l131RestCost; wr_omega

end MinorDecomp.Wall
