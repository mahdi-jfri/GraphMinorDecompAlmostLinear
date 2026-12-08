module

public import MinorDecomp.Wall.Lemma131AlgoSpec
import MinorDecomp.Wram.FastArithHook

/-!
# The top of the program of Lemma 13.1: stages 3B to 4C

The program of Lemma 13.1 (`lem:wall-state`, Section 13) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026)
runs its stages one after the other in one free region (`Lemma131AlgoSpec.lean`). This file runs
the last four, 3B, 4A, 4B and 4C (`l131TopTail`), from the state that stage 3A leaves.

Each stage takes its memory from the start of the free region and returns the end of what it
used. The sizes of stages 3B, 4A and 4B depend on what stage 3A found (the lengths of the two
traces, the number of kept cells, the number of faces of the sphere map) and on what stage 4A
found (the number of cells of the annulus). The spec asks for the largest sizes these can have
(`l131TailSpace`, `l131TailCost`), which depend only on the input of stage 2.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

@[expose] public section

/-- Run stages 3B, 4A, 4B and 4C, each at the end of the one before, and return the end of the
memory that stage 4C used. -/
wram_def l131TopTail (s3BP s4AP s4BP s4CP : ℕ) (pCAHp, pS2, pS3A, pS3B, hp) {
  pS4A := s3BP(pS2, pS3A, pS3B)
  pS4B := s4AP(pS2, pS3A, pS3B, pS4A)
  p4RR := s4BP(pS2, pS3A, pS3B, pS4A, pS4B)
  vEnd := s4CP(pCAHp, pS2, pS3A, pS3B, pS4A, pS4B, p4RR, hp)
  return vEnd
}

/-- The input of `l131TopTail`: the state after stage 3A, the `23` words of the header at `hp`,
the input wall `W` (as for `L131S4CIn`), and the end `E` of the free region. -/
structure L131TailIn where
  /-- The state after stage 3A, and the starts of stages 3A and 3B. -/
  s : L131Stage3BInput
  /-- The `23` words of the header. -/
  hp : ℕ
  /-- The height of the input wall. -/
  hW : ℕ
  /-- The input wall. -/
  W : Wall s.u.G hW hW
  /-- The rows of the chosen subwall fit in `W`. -/
  hr0_le : claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + (6 * s.u.σ + 21) ≤ hW
  /-- Row `i` of the chosen subwall lies in row `r₀ + i` of `W`. -/
  hr0_sub : ∀ i < 6 * s.u.σ + 21,
    (candSubwallInterior (by have := s.u.hσ; wr_omega : 3 ≤ 6 * s.u.σ + 21) s.u.W₀ s.u.a₀).rowVerts i ⊆
      W.rowVerts (claim13AR0 s.u.p (6 * s.u.σ + 21) s.u.a₀.1 + 2 + i)
  /-- The end of the free region. -/
  E : ℕ

/-- The memory of stages 3B to 4C, at the largest sizes: both traces have at most `n` flags, at
most `nC` cells are kept, and the sphere map has at most `4 rLen` flags. -/
def l131TailSpace (u : L131Stage2Input) : ℕ :=
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
  l131Stage3BSpace u.G.n u.G.n nC u.G.n u.G.m rLen +
  l131Stage4ASpace u.G.n u.G.n nC nC (4 * rLen) +
  l131Stage4BSpace u.G.n u.G.m rLen nC + l131S4CSpace u.G.m u.σ u.G.n

/-- The time of stages 3B to 4C, at the same largest sizes. -/
def l131TailCost (u : L131Stage2Input) : ℕ :=
  let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
  let n := u.G.n; let m := u.G.m
  l131Stage3BCost n n nC m rLen n (4 * rLen) nC rLen rLen +
  l131Stage4ACost (4 * rLen) n nC (4 * rLen) n nC rLen n +
  l131Stage4BCost m nC rLen m m n rLen n +
  l131S4CCost m u.σ n + 200

/-- Word-RAM specification of `l131TopTail`.

* **Arguments:** `[pCAHp, pS2, pS3A, pS3B, hp]`.
* **Precondition:** the state after stage 3A (`l131Stage3APersistAssn`, `l131Stage3ATempAssn`),
  `23` free words at `hp`, and the free region from `pS3B` to `E`, which holds `l131TailSpace`.
* **Postcondition:** the output of stage 4C (`l131OutAssn`, `L131OutFacts`) for an output `o4` of
  stage 4A; the returned end is at most `pS3B + l131TailSpace`, and the region from it to `E`
  stays free. -/
def l131TailSpec (w : ℕ) : Spec L131TailIn where
  pre := fun x args =>
    let s := x.s; let u := s.u; let o := s.o
    let rLen := u.s₀.R.encode.length; let nC := u.s₀.R.cells.length
    let oeLen := u.origE.length; let h := 6 * u.σ + 21
    ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.hp] ∧ 1 < 2 ^ w ∧ u.d.Fits w ∧
      u.Z.card = u.zCnt ∧
      (∀ i : Fin u.zCnt, u.zList.getD i.1 0 ∈ u.Z) ∧
      Function.Injective (fun i : Fin u.zCnt => u.zList.getD i.1 0) ∧
      u.pCAHp + 3 < 2 ^ w ∧
      u.d.rInt + 4 * u.σ + 11 < 2 ^ w ∧ 2 * u.σ + 14 < 2 ^ w ∧
      u.pG + u.G.encode.length < 2 ^ w ∧
      u.pBuf + l131Stage2Space u.G.n u.G.m oeLen rLen nC < 2 ^ w ∧
      s.pS3A + l131Stage3ASpace u.G.n h o.T.map.F < 2 ^ w ∧
      s.pS3B + l131TailSpace u ≤ x.E ∧ x.E < 2 ^ w ∧ x.hp + 23 < 2 ^ w⌝ *
    l131Stage3APersistAssn u o s.pS3A * l131Stage3ATempAssn u o s.pS3A *
    Assn.free x.hp 23 * Assn.free s.pS3B (x.E - s.pS3B)
  post := fun x args ret =>
    let s := x.s; let u := s.u
    ⨆ (o4 : L131Stage4AOut s) (C_work : Fin u.σ → Cycle) (P_work : Fin u.σ → Path)
      (rows : Fin (3 * u.σ + 4) → Fin x.hW)
      (pRsph : ℕ) (pGws : ℕ) (pSwork : ℕ) (pRwork : ℕ) (pVsW : ℕ) (pEW : ℕ) (pCwork : ℕ)
      (pPwork : ℕ) (pRows : ℕ),
      ⌜args = [u.pCAHp, u.pBuf, s.pS3A, s.pS3B, x.hp] ∧ ret ≤ s.pS3B + l131TailSpace u ∧
        L131OutFacts s o4 x.W C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW pCwork
          pPwork pRows ret⌝ *
      l131OutAssn s o4 x.hp C_work P_work rows pRsph pGws pSwork pRwork pVsW pEW pCwork pPwork
        pRows *
      Assn.free ret (x.E - ret)

end

/-- Cut the first `m` words off a free region that ends at `E`. -/
public lemma c1_free_cut (a m E : ℕ) (h : a + m ≤ E) :
    Assn.free a (E - a) = Assn.free a m * Assn.free (a + m) (E - (a + m)) := by
  rw [show E - a = m + (E - (a + m)) by wr_omega]
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

/-- The memory of stage 3B grows with the lengths of the two traces. -/
public lemma l131Stage3BSpace_mono {lenE lenE' lenW lenW' nC n m rLen : ℕ} (hE : lenE ≤ lenE')
    (hW : lenW ≤ lenW') :
    l131Stage3BSpace lenE lenW nC n m rLen ≤ l131Stage3BSpace lenE' lenW' nC n m rLen := by
  unfold l131Stage3BSpace l131RunPhase3SphPESpace l131Phase3SphPESpace; wr_omega

/-- The memory of stage 4A grows with the length of the working trace, the number of kept
cells and the number of faces of the sphere map. -/
public lemma l131Stage4ASpace_mono {lenW lenW' n kSph kSph' nC fSph fSph' : ℕ} (hW : lenW ≤ lenW')
    (hk : kSph ≤ kSph') (hf : fSph ≤ fSph') :
    l131Stage4ASpace lenW n kSph nC fSph ≤ l131Stage4ASpace lenW' n kSph' nC fSph' := by
  unfold l131Stage4ASpace l131RunPhase4Peel2Space l131PeelBufSpace l131RunPhase4PostSpace
    l131Phase4PostSpace
  wr_omega

/-- The memory of stage 4B grows with the number of cells of the annulus. -/
public lemma l131Stage4BSpace_mono {n m rLen kAnn kAnn' : ℕ} (hk : kAnn ≤ kAnn') :
    l131Stage4BSpace n m rLen kAnn ≤ l131Stage4BSpace n m rLen kAnn' := by
  unfold l131Stage4BSpace l131RunPhase4EdgesSpace l131Phase4WorkEdgesSpace; wr_omega

/-- The time of stage 3B grows with the lengths of the two traces, the number of faces of the
sphere map, the number of kept cells and their total size. -/
public lemma l131Stage3BCost_mono {lenE lenE' lenW lenW' nC m rLen n fSph fSph' kSph kSph' totE totE'
    totV totV' : ℕ} (h1 : lenE ≤ lenE') (h2 : lenW ≤ lenW') (h3 : fSph ≤ fSph')
    (h4 : kSph ≤ kSph') (h5 : totE ≤ totE') (h6 : totV ≤ totV') :
    l131Stage3BCost lenE lenW nC m rLen n fSph kSph totE totV ≤
      l131Stage3BCost lenE' lenW' nC m rLen n fSph' kSph' totE' totV' := by
  simp only [l131Stage3BCost, l131RunPhase3SphPECost, spherePostPeelCost, mapLookupArrayCost,
    filterCellsAndFacesCost, l131Phase3SphEdgesCost, bucketByOwnerCost, countBucketsCost,
    prefixSumBucketsCost, scatterBucketsCost, collectCenterEdgesCost, l131Stage3BHiCost,
    l131RunPhase3SphVCost, l131Phase3SphVertsCost, markSliceValCost, collectCenterVertsCost,
    l131RunPhase3SphEmitCost, l131Phase3SphEmitCost]
  wr_omega

/-- The time of stage 4A grows with its sizes. -/
public lemma l131Stage4ACost_mono {fSph fSph' lenW lenW' kSph kSph' fWork fWork' ceVLen kAnn kAnn'
    totV totV' n : ℕ} (h1 : fSph ≤ fSph') (h2 : lenW ≤ lenW') (h3 : kSph ≤ kSph')
    (h4 : fWork ≤ fWork') (h5 : kAnn ≤ kAnn') (h6 : totV ≤ totV') :
    l131Stage4ACost fSph lenW kSph fWork ceVLen kAnn totV n ≤
      l131Stage4ACost fSph' lenW' kSph' fWork' ceVLen kAnn' totV' n := by
  simp only [l131Stage4ACost, l131RunPhase4Peel2Cost, l131PeelRunWithFacesCost, peelFromDescCost,
    peelMapSideCost, peelMapScanCost, peelMapBuildCost, markCycleFlagsCost, traceSideScanCost,
    alignCycleBySideCost, collectKeptFlagsCost, copyPeeledTablesCost, rewirePeelT1Cost,
    l131Stage4AHiCost, l131RunPhase4PostCost, workPostPeelCost, mapLookupArrayCost,
    markSliceValCost, filterSubCellsAndFacesCost, l131RunPhase4VertsCost, l131Phase4WorkVertsCost,
    collectWorkVertsCost]
  wr_omega

/-- The time of stage 4B grows with the number of cells of the annulus, their total size and
the length of the working trace. -/
public lemma l131Stage4BCost_mono {ceELen kAnn kAnn' totE totE' m mW lenW lenW' rLen n : ℕ}
    (h1 : kAnn ≤ kAnn') (h2 : totE ≤ totE') (h3 : lenW ≤ lenW') :
    l131Stage4BCost ceELen kAnn totE m mW lenW rLen n ≤
      l131Stage4BCost ceELen kAnn' totE' m mW lenW' rLen n := by
  simp only [l131Stage4BCost, l131RunPhase4EdgesCost, l131Phase4WorkEdgesCost, markSliceValCost,
    workCollectBucketEdgesCost, collectWorkEdgesCost, bucketByOwnerCost, countBucketsCost,
    prefixSumBucketsCost, scatterBucketsCost, l131Stage4BHiCost, l131RunPhase4SocCost,
    emitWorkSocietyCost, emitRelabelSliceCost, l131RunPhase4RendCost, l131Phase4WorkRendCost]
  wr_omega

private lemma c1t_hide_post {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ Q' : Outcome → Regs → Assn, Q' = Q → SE w p names l c Hs s Q') :
    SE w p names l c Hs s Q := h Q rfl

public theorem l131TopTail_meets {w : ℕ} {p : Program} {f s3BP s4AP s4BP s4CP : ℕ}
    (hp : p.procs[f]? = some (l131TopTail s3BP s4AP s4BP s4CP))
    (h3B : Meets w p s3BP ((l131Stage3BSpec w).withCost fun s _ =>
      l131Stage3BCost s.o.Γ_e.length s.o.Γ_w.length s.u.s₀.R.cells.length s.u.G.m
        s.u.s₀.R.encode.length s.u.G.n s.o.M_sph.F s.o.keptSphIdxs.length
        ((s.o.keptSphIdxs.map Fin.val).map fun i =>
          ((s.u.R0.cells.getD i emptyCell).edges).length).sum
        ((s.o.keptSphIdxs.map Fin.val).map fun i =>
          ((s.u.R0.cells.getD i emptyCell).verts).length).sum))
    (h4A : Meets w p s4AP ((l131Stage4ASpec w).withCost fun x _ =>
      let s := x.s; let u := s.u; let o := s.o
      l131Stage4ACost o.M_sph.F o.Γ_w.length o.keptSphIdxs.length
        o.M_sph.F u.G.n o.keptSphIdxs.length
        (start (fun i => (u.R0.cells.getD i emptyCell).verts) u.s₀.R.cells.length) u.G.n))
    (h4B : Meets w p s4BP ((l131Stage4BSpec w).withCost fun x _ =>
      let u := x.s.u; let o := x.s.o; let o4 := x.o4
      let fE := fun i => (u.R0.cells.getD i emptyCell).edges
      l131Stage4BCost u.G.m o4.annIdxs.length (start fE u.s₀.R.cells.length)
        u.G.m u.G.m o.Γ_w.length u.s₀.R.encode.length u.G.n))
    (h4C : Meets w p s4CP ((l131S4CSpec w).withCost fun x _ =>
      l131S4CCost x.s.u.G.m x.s.u.σ x.s.u.G.n)) :
    Meets w p f ((l131TailSpec w).withCost fun x _ => l131TailCost x.s.u) := by
  sep_enter x with hw1 hFits hZcard hZmem hZinj hpCA hrInt hsig hpG hpS2 hpS3A hTS hE hhp
  rcases x with ⟨⟨u, o, pS3A, pS3B⟩, hp, hW, W, hr0_le, hr0_sub, E⟩
  dsimp only at hw1 hFits hZcard hZmem hZinj hpCA hrInt hsig hpG hpS2 hpS3A hTS hE hhp ⊢
  apply c1t_hide_post; intro Q' hQ'
  have hM3 := s3b_math_facts u o hZcard hZmem hZinj
  have hS3B := l131Stage3BSpace_mono (nC := u.s₀.R.cells.length) (n := u.G.n) (m := u.G.m)
    (rLen := u.s₀.R.encode.length) hM3.hGe_le hM3.hGw_le
  have hS4A := l131Stage4ASpace_mono (n := u.G.n) (nC := u.s₀.R.cells.length) hM3.hGw_le
    hM3.hk_le_nC (le_trans hM3.hMsF_le_F hM3.hF_le_capF)
  unfold l131TailSpace at hTS
  dsimp only at hTS
  sep_apply (c1_free_cut pS3B
    (l131Stage3BSpace o.Γ_e.length o.Γ_w.length u.s₀.R.cells.length u.G.n u.G.m
      u.s₀.R.encode.length) E (by wr_omega))
  sep_apply (c1_free_cut (pS3B + l131Stage3BSpace o.Γ_e.length o.Γ_w.length u.s₀.R.cells.length
      u.G.n u.G.m u.s₀.R.encode.length)
    (l131Stage4ASpace o.Γ_w.length u.G.n o.keptSphIdxs.length u.s₀.R.cells.length o.M_sph.F) E
    (by wr_omega))
  have hb3B : pS3B + l131Stage3BSpace o.Γ_e.length o.Γ_w.length u.s₀.R.cells.length u.G.n u.G.m
      u.s₀.R.encode.length < 2 ^ w := by wr_omega
  sep_step from (⟨u, o, pS3A, pS3B⟩ : L131Stage3BInput)
  rw [← hpS4A]
  have hb4A : pS4A + l131Stage4ASpace o.Γ_w.length u.G.n o.keptSphIdxs.length
      u.s₀.R.cells.length o.M_sph.F < 2 ^ w := by wr_omega
  sep_step from (⟨⟨u, o, pS3A, pS3B⟩, pS4A⟩ : L131Stage4AInput)
  rw [← hpS4B]
  have hM4 := s4a_math_facts ⟨u, o, pS3A, pS3B⟩ o4 hZcard hZmem hZinj
  have hS4B := l131Stage4BSpace_mono (n := u.G.n) (m := u.G.m) (rLen := u.s₀.R.encode.length)
    (le_trans hM4.hAnn_le hM3.hk_le_nC)
  sep_apply (c1_free_cut pS4B (l131Stage4BSpace u.G.n u.G.m u.s₀.R.encode.length o4.annIdxs.length)
    E (by wr_omega))
  sep_apply (c1_free_cut
    (pS4B + l131Stage4BSpace u.G.n u.G.m u.s₀.R.encode.length o4.annIdxs.length)
    (l131S4CSpace u.G.m u.σ u.G.n) E (by wr_omega))
  have hb4B : pS4B + l131Stage4BSpace u.G.n u.G.m u.s₀.R.encode.length o4.annIdxs.length < 2 ^ w :=
    by wr_omega
  sep_step from (⟨⟨u, o, pS3A, pS3B⟩, o4, pS4A, pS4B⟩ : L131Stage4BInput)
  rw [← hp4RR]
  have h4CPre : L131S4CPre w ⟨⟨u, o, pS3A, pS3B⟩, o4, pS4A, pS4B, p4RR, hp, hW, W, hr0_le,
      hr0_sub⟩ :=
    ⟨hw1, hFits, hZcard, hZmem, hZinj, hpCA, hrInt, hsig, hpG, hpS2, hpS3A, hb3B, hb4A, hb4B,
      by change p4RR + l131S4CSpace u.G.m u.σ u.G.n < 2 ^ w; wr_omega, hhp, by dsimp only; wr_omega,
      by dsimp only; wr_omega, by dsimp only; wr_omega⟩
  sep_step from (⟨⟨u, o, pS3A, pS3B⟩, o4, pS4A, pS4B, p4RR, hp, hW, W, hr0_le, hr0_sub⟩ : L131S4CIn)
  have hret : p4RR + l131S4CSpace u.G.m u.σ u.G.n ≤ pS3B + l131TailSpace u := by
    unfold l131TailSpace; dsimp only; wr_omega
  have hR0_len : u.R0.cells.length = u.s₀.R.cells.length := List.length_map _
  have hkept_nd : o.keptSphIdxs.Nodup := List.nodup_finRange _ |>.filter _
  have hE1 := le_trans (c1_cell_sum_le_start o.keptSphIdxs hkept_nd
    (fun i => (u.R0.cells.getD i emptyCell).edges)) (le_of_eq (congrArg _ hR0_len))
  have hV1 := le_trans (c1_cell_sum_le_start o.keptSphIdxs hkept_nd
    (fun i => (u.R0.cells.getD i emptyCell).verts)) (le_of_eq (congrArg _ hR0_len))
  have hc3B := l131Stage3BCost_mono (nC := u.s₀.R.cells.length) (m := u.G.m)
    (rLen := u.s₀.R.encode.length) (n := u.G.n) hM3.hGe_le hM3.hGw_le
    (le_trans hM3.hMsF_le_F hM3.hF_le_capF) hM3.hk_le_nC (le_trans hE1 hM3.hE_le)
    (le_trans hV1 hM3.hV_le)
  have hc4A := l131Stage4ACost_mono (ceVLen := u.G.n) (n := u.G.n)
    (le_trans hM3.hMsF_le_F hM3.hF_le_capF) hM3.hGw_le hM3.hk_le_nC
    (le_trans hM3.hMsF_le_F hM3.hF_le_capF) hM3.hk_le_nC hM3.hV_le
  have hc4B := l131Stage4BCost_mono (ceELen := u.G.m) (m := u.G.m) (mW := u.G.m)
    (rLen := u.s₀.R.encode.length) (n := u.G.n) (le_trans hM4.hAnn_le hM3.hk_le_nC)
    hM3.hE_le hM3.hGw_le
  have hcost : l131Stage3BCost o.Γ_e.length o.Γ_w.length u.s₀.R.cells.length u.G.m
      u.s₀.R.encode.length u.G.n o.M_sph.F o.keptSphIdxs.length
      ((o.keptSphIdxs.map Fin.val).map fun i => ((u.R0.cells.getD i emptyCell).edges).length).sum
      ((o.keptSphIdxs.map Fin.val).map fun i => ((u.R0.cells.getD i emptyCell).verts).length).sum +
      l131Stage4ACost o.M_sph.F o.Γ_w.length o.keptSphIdxs.length o.M_sph.F u.G.n
        o.keptSphIdxs.length (start (fun i => (u.R0.cells.getD i emptyCell).verts)
          u.s₀.R.cells.length) u.G.n +
      l131Stage4BCost u.G.m o4.annIdxs.length
        (start (fun i => (u.R0.cells.getD i emptyCell).edges) u.s₀.R.cells.length)
        u.G.m u.G.m o.Γ_w.length u.s₀.R.encode.length u.G.n +
      l131S4CCost u.G.m u.σ u.G.n + 100 ≤ l131TailCost u := by
    unfold l131TailCost; dsimp only; wr_omega
  clear hc3B hc4A hc4B hE1 hV1 hTS hS3B hS4A hS4B h4CPre
  subst hQ'
  sep_step

end MinorDecomp.Wall
