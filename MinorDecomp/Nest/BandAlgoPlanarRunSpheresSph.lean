/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresPeel
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresCopy
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresMasks
public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSphFacts
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# One Opening Sphere of Stage (e) (`lpRunSpheresSph`)

`lpRunSpheresSph` builds all tables of one opening sphere (calls 21 to 23 for one opening):

1. the terminals of the opening (`layerBuildOpening`) into slot `27`;
2. the top trace of the other opening (`lpRunSpheresFetch`) into slot `3`;
3. the peel of the sphere along that trace (`lpRunSpheresPeel`), into the slots of `S` words from
   the base `b`;
4. the copies of the map words, the faces and the trace offsets (`lpRunSpheresCopy`);
5. the masks of all levels (`lpRunSpheresMasks`).

The post holds the tables of `lpRunSphTabs` at the pointers `LpRunSphIn.ptrs`, the four tables of
the sphere map, the numbers `[F, fOpen, fOut, kc]` and the top list.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- The data of one opening sphere: the data of the peel, the ends and the two lists of the
opening, and the traces of the other opening. -/
structure LpRunSphIn where
  pl : LpRunSphPeelIn
  cStart : ℕ
  cEnd : ℕ
  inSide : List ℕ
  inGap : List ℕ
  Γos : List (List ℕ)

namespace LpRunSphIn

variable (x : LpRunSphIn)

/-- The level data of the sphere. -/
noncomputable def lv : LpRunSphLvIn := lpRunSphLv x.pl.sp x.pl.G x.pl.S

/-- The pointers of the tables of the sphere in its slots from `b`, with the masks at `pInV`,
`pInE`, and the core masks in the top block of `pCV`, `pCE`. -/
def ptrs (b pInV pInE pCV pCE : ℕ) : LpRunSphPtrs :=
  let S := x.pl.S
  ⟨b + 28 * S, b + 27 * S, b + 29 * S, b + 17 * S, b + 18 * S, b + 19 * S, b + 20 * S,
    b + 21 * S, b + 22 * S, b + 23 * S, b + 15 * S, b + 16 * S, b + 24 * S, b + 25 * S,
    b + 30 * S, pInV, pInE, pCV + (3 * x.pl.n + 1) * x.pl.G.n, pCE + (3 * x.pl.n + 1) * x.pl.G.m⟩

/-- The facts that the build of one opening sphere needs. -/
structure Ok : Prop where
  hpl : x.pl.Ok
  hports : x.pl.ports = bandOpeningDet x.cStart x.cEnd x.inSide x.inGap
  hΓo : x.pl.Γo = x.Γos.getD (3 * x.pl.n + 1) []
  hlv : ∀ j < 3 * x.pl.n + 2, x.lv.Ok j
  hfo : x.pl.sp.fOpen < x.pl.sp.M.F
  hcl : x.pl.sp.M.toMap.IsClosed
  hΓs : x.pl.Γs.length = 3 * x.pl.n + 2
  hTo : 3 * x.pl.n + 1 < x.Γos.length
  hSE : 1 + 4 * x.pl.sp.M.F ≤ x.pl.S
  hSO : 2 + x.inSide.length + x.inGap.length ≤ x.pl.S
  hSL : 3 * x.pl.n + 3 ≤ x.pl.S

end LpRunSphIn

/-- The CSR tables of the cycles of the levels. -/
def lpRunSphDTabs (Ds : List Cycle) (pDVF pDVO pDEF pDEO : ℕ) : Assn :=
  Assn.list pDVF (Ds.map Cycle.verts).flatten * Assn.list pDVO (csrListOffs (Ds.map Cycle.verts)) *
  Assn.list pDEF (Ds.map Cycle.edges).flatten * Assn.list pDEO (csrListOffs (Ds.map Cycle.edges))

/-- The input tables of one opening sphere that stay as they are. -/
def lpRunSphInTabs (x : LpRunSphIn)
    (pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh pGF pGO pOF pOO pDVF pDVO pDEF pDEO
      pSide pGap : ℕ) : Assn :=
  lpRunSphRefTabs x.pl.rb x.pl.chTab pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh *
  Assn.list pGF x.pl.Γs.flatten * Assn.list pGO (csrListOffs x.pl.Γs) *
  Assn.list pOF x.Γos.flatten * Assn.list pOO (csrListOffs x.Γos) *
  lpRunSphDTabs x.pl.Ds pDVF pDVO pDEF pDEO * Assn.list pSide x.inSide * Assn.list pGap x.inGap

/-- The pointers of the input tables of one opening sphere fit in a word. -/
def LpRunSphInFits (x : LpRunSphIn) (w : ℕ)
    (pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh pGF pGO pOF pOO pDVF pDVO pDEF pDEO
      pSide pGap : ℕ) : Prop :=
  LpRunSphRefFits x.pl.rb x.pl.chTab w pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh ∧
  pGF + x.pl.Γs.flatten.length < 2 ^ w ∧ pGO + x.pl.Γs.length + 1 < 2 ^ w ∧
  pOF + x.Γos.flatten.length < 2 ^ w ∧ pOO + x.Γos.length + 1 < 2 ^ w ∧
  pDVF + (x.pl.Ds.map Cycle.verts).flatten.length < 2 ^ w ∧ pDVO + x.pl.Ds.length + 1 < 2 ^ w ∧
  pDEF + (x.pl.Ds.map Cycle.edges).flatten.length < 2 ^ w ∧ pDEO + x.pl.Ds.length + 1 < 2 ^ w ∧
  pSide + x.inSide.length < 2 ^ w ∧ pGap + x.inGap.length < 2 ^ w ∧
  x.cStart < 2 ^ w ∧ x.cEnd < 2 ^ w

/-- Build the tables of one opening sphere. -/
wram_def lpRunSpheresSph (openP fetchP peelP copyP masksP : ℕ)
    (b, S, cS, cE, pSide, nSide, pGap, nGap, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO,
      pEF, pEO, pCh, pGF, pGO, pOF, pOO, pDVF, pDVO, pDEF, pDEO, F, outerRef, fOpenRef, nc, gL,
      nI, gn, gm, pInV, pInE, pCV, pCE, pScr) {
  np := openP(cS, cE, pSide, nSide, pGap, nGap, b + 27 * S)
  lo := fetchP(pOF, pOO, 3 * nI + 1, b + 3 * S)
  F2 := peelP(b, S, pT0, pT1, pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO,
    F, lo, outerRef, fOpenRef, nc, gL, 3 * nI + 1)
  fo := mem[b + 14 * S + 1]
  kc := mem[b + 14 * S + 3]
  r := copyP(b, S, F2, kc, pGO, 3 * nI + 3)
  r := masksP(b + 9 * S, F2, fo, kc, b + 20 * S, b + 15 * S, b + 25 * S, b + 30 * S, pDVF, pDVO,
    pDEF, pDEO, gn, gm, pInV, pInE, pCV, pCE, pScr, S, 3 * nI + 2)
  return F2
}

/-- Spec of `lpRunSpheresSph`. -/
def lpRunSpheresSphSpec (w : ℕ) : Spec LpRunSphIn where
  pre := fun x args =>
    let S := x.pl.S
    let nLev := 3 * x.pl.n + 2
    ⨆ (b : ℕ) (pSide : ℕ) (pGap : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ)
      (pFB : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ)
      (pGO : ℕ) (pOF : ℕ) (pOO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ) (pDEO : ℕ) (pInV : ℕ)
      (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (pScr : ℕ),
      ⌜args = [b, S, x.cStart, x.cEnd, pSide, x.inSide.length, pGap, x.inGap.length, pT0, pT1,
          pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO, pOF, pOO, pDVF, pDVO,
          pDEF, pDEO, x.pl.rb.M_ref.F, x.pl.rb.outer_ref, x.pl.fOpenRef,
          x.pl.rb.surfCells.length, x.pl.Γs.flatten.length, x.pl.n, x.pl.G.n, x.pl.G.m, pInV,
          pInE, pCV, pCE, pScr] ∧ x.Ok ∧
        LpRunSphInFits x w pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh pGF pGO pOF pOO
          pDVF pDVO pDEF pDEO pSide pGap ∧
        b + 31 * S < 2 ^ w ∧ pInV + nLev * x.pl.G.n < 2 ^ w ∧ pInE + nLev * x.pl.G.m < 2 ^ w ∧
        pCV + nLev * x.pl.G.n < 2 ^ w ∧ pCE + nLev * x.pl.G.m < 2 ^ w ∧
        pScr + nLev * (5 * S) < 2 ^ w ∧ 5 < 2 ^ w⌝ *
      lpRunSphInTabs x pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh pGF pGO pOF pOO pDVF
        pDVO pDEF pDEO pSide pGap *
      Assn.free b (31 * S) *
      Assn.free pInV (nLev * x.pl.G.n) * Assn.free pInE (nLev * x.pl.G.m) *
      Assn.free pCV (nLev * x.pl.G.n) * Assn.free pCE (nLev * x.pl.G.m) *
      Assn.free pScr (nLev * (5 * S))
  post := fun x args ret =>
    let S := x.pl.S
    let sp := x.pl.sp
    ⨆ (b : ℕ) (pSide : ℕ) (pGap : ℕ) (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (pFA : ℕ)
      (pFB : ℕ) (pPF : ℕ) (pPO : ℕ) (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pCh : ℕ) (pGF : ℕ)
      (pGO : ℕ) (pOF : ℕ) (pOO : ℕ) (pDVF : ℕ) (pDVO : ℕ) (pDEF : ℕ) (pDEO : ℕ) (pInV : ℕ)
      (pInE : ℕ) (pCV : ℕ) (pCE : ℕ) (pScr : ℕ),
      ⌜args = [b, S, x.cStart, x.cEnd, pSide, x.inSide.length, pGap, x.inGap.length, pT0, pT1,
          pT2, pLab, pFA, pFB, pPF, pPO, pVF, pVO, pEF, pEO, pCh, pGF, pGO, pOF, pOO, pDVF, pDVO,
          pDEF, pDEO, x.pl.rb.M_ref.F, x.pl.rb.outer_ref, x.pl.fOpenRef,
          x.pl.rb.surfCells.length, x.pl.Γs.flatten.length, x.pl.n, x.pl.G.n, x.pl.G.m, pInV,
          pInE, pCV, pCE, pScr] ∧ ret = sp.M.F⌝ *
      lpRunSphInTabs x pT0 pT1 pT2 pLab pFA pFB pPF pPO pVF pVO pEF pEO pCh pGF pGO pOF pOO pDVF
        pDVO pDEF pDEO pSide pGap *
      lpRunSphTabs sp (x.ptrs b pInV pInE pCV pCE) x.pl.ch *
      lpRunSphMapTabs sp.M (b + 9 * S) (b + 10 * S) (b + 11 * S) (b + 12 * S) *
      Assn.list (b + 14 * S) [sp.M.F, sp.fOpen, sp.fOut, sp.cells.length] *
      Assn.list (b + 26 * S) sp.topList

/-- Time of `lpRunSpheresSph`. -/
def lpRunSpheresSphCost (S n : ℕ) : ℕ := (3 * n + 2) * (1500 * S + 1600) + 4600 * S + 3000

end

namespace LpRunSphPeelIn

variable (x : LpRunSphPeelIn)

theorem sp_eq : x.sp = lpPeelSphereDet x.G x.n x.rb x.fOpenRef x.ports x.Ds x.Γs x.Γo := rfl

theorem sp_D : x.sp.D = x.Ds := lpRunSph_D_eq ..

theorem sp_ports : x.sp.ports = x.ports := lpRunSph_ports_eq ..

theorem sp_gam_offs : csrListOffs x.sp.Γ = csrListOffs x.Γs := lpRunSph_gam_offs ..

theorem sp_face : x.sp.cells.map Cell.face = x.sp.faceAs := lpRunSph_face_eq ..

theorem sp_faceAs_length : x.sp.faceAs.length = x.sp.cells.length := by
  rw [← x.sp_face, List.length_map]

theorem sp_Γ_length : x.sp.Γ.length = x.Γs.length := lpRunSph_Γ_length ..

theorem sp_Γ_flatten_length : x.sp.Γ.flatten.length = x.Γs.flatten.length :=
  lpRunSph_Γ_flatten_length ..

end LpRunSphPeelIn

/-- The 31 slots of a sphere: slots `0` to `2`, slot `3`, slots `4` to `26`, then slots `27` to
`30` one by one. -/
private theorem lpRunSphSp_slots (b S : ℕ) :
    Assn.free b (31 * S) = Assn.free b (3 * S) * (Assn.free (b + 3 * S) S *
      (Assn.free (b + 4 * S) (23 * S) * (Assn.free (b + 27 * S) S * (Assn.free (b + 28 * S) S *
        (Assn.free (b + 29 * S) S * Assn.free (b + 30 * S) S))))) := by
  rw [show 31 * S = 3 * S + (S + (23 * S + (S + (S + (S + S))))) by ring, Assn.free_add',
    Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    show b + 3 * S + S = b + 4 * S by ring, show b + 4 * S + 23 * S = b + 27 * S by ring,
    show b + 27 * S + S = b + 28 * S by ring, show b + 28 * S + S = b + 29 * S by ring,
    show b + 29 * S + S = b + 30 * S by ring]

/-- The tables that the masks of the levels read, from the slots of `S` words from `b`. -/
private theorem lpRunSphSp_lvTabs (M : NodeMap) (fOpen : ℕ) (cells : List Cell)
    (faceAs : List ℕ) (Γs : List (List ℕ)) (Ds : List Cycle) (n m S b pGO pDVF pDVO pDEF pDEO : ℕ) :
    Assn.list (b + 9 * S) (mapT0Table M.toMap) * Assn.list (b + 10 * S) (mapT1Table M.toMap) *
      Assn.list (b + 11 * S) (mapT2Table M.toMap) * Assn.list (b + 12 * S) (nodeMapLabEnc M) *
      Assn.list (b + 20 * S) (cells.map Cell.verts).flatten *
      Assn.list (b + 21 * S) (csrListOffs (cells.map Cell.verts)) *
      Assn.list (b + 22 * S) (cells.map Cell.edges).flatten *
      Assn.list (b + 23 * S) (csrListOffs (cells.map Cell.edges)) *
      Assn.list (b + 15 * S) faceAs * Assn.list (b + 25 * S) Γs.flatten *
      Assn.list pGO (csrListOffs Γs) * lpRunSphDTabs Ds pDVF pDVO pDEF pDEO =
    lpRunSphLvTabs ⟨M, fOpen, cells, faceAs, Γs, Ds, n, m, S⟩ (b + 9 * S) (b + 20 * S)
      (b + 15 * S) (b + 25 * S) pGO pDVF pDVO pDEF pDEO := by
  simp only [lpRunSphLvTabs, lpRunSphDTabs, ← mul_assoc]
  rw [show b + 9 * S + S = b + 10 * S by ring, show b + 9 * S + 2 * S = b + 11 * S by ring,
    show b + 9 * S + 3 * S = b + 12 * S by ring, show b + 20 * S + S = b + 21 * S by ring,
    show b + 20 * S + 2 * S = b + 22 * S by ring, show b + 20 * S + 3 * S = b + 23 * S by ring]

/-- The masks of the levels below the top, then the masks of the top level. -/
private theorem lpRunSphSp_split (f : ℕ → List ℕ) (c p k K : ℕ) (hK : K = k + 1)
    (hf : ∀ j, (f j).length = c) :
    Assn.list p (LpRunSphLvIn.flat f K) =
      Assn.list p (LpRunSphLvIn.flat f k) * Assn.list (p + k * c) (f k) := by
  rw [hK, LpRunSphLvIn.flat_snoc hf]

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresSph_meets {w : ℕ} {p : Program} {fn openP fetchP peelP copyP masksP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresSph openP fetchP peelP copyP masksP))
    (hop : Meets w p openP ((layerBuildOpeningSpec w).withCost fun x _ =>
      55 * (x.2.2.1.length + x.2.2.2.length) + 70))
    (hfe : Meets w p fetchP ((lpRunSpheresFetchSpec w).withCost fun x _ =>
      lpRunSpheresFetchCost (x.1.getD x.2 []).length))
    (hpe : Meets w p peelP ((lpRunSpheresPeelSpec w).withCost fun x _ =>
      lpRunSpheresPeelCost x.S))
    (hco : Meets w p copyP ((lpRunSpheresCopySpec w).withCost fun x _ =>
      lpRunSpheresCopyCost x.S))
    (hma : Meets w p masksP ((lpRunSpheresMasksSpec w).withCost fun x _ =>
      lpRunSpheresMasksCost x.1.S x.2)) :
    Meets w p fn ((lpRunSpheresSphSpec w).withCost fun x _ =>
      lpRunSpheresSphCost x.pl.S x.pl.n) := by
  sep_enter x with hok hfit hb hpV hpE hpCV hpCE hpS hw5
  obtain ⟨hpl, hports, hΓo, hlv, hfo, hcl, hΓs, hTo, hSE, hSO, hSL⟩ := hok
  have hplOk := hpl
  obtain ⟨hM, hχ, hC, hGo, hfoR, htop, hGs, hfaL, hfbL, hch, hfaF, hfbF, hchF, hS19, hSo, hSF,
    hSc, hSP, hSV, hSE', hSG, hST⟩ := hpl
  obtain ⟨hrf, hpGF, hpGO, hpOF, hpOO, hDVF, hDVO, hDEF, hDEO, hpSd, hpGp, hcS, hcE⟩ := hfit
  have hrf' := hrf
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hrf'
  dsimp only [lpRunSpheresSphCost, lpRunSpheresFetchCost, lpRunSpheresPeelCost,
    lpRunSpheresCopyCost, lpRunSpheresMasksCost] at *
  simp only [lpRunSphInTabs]
  sep_apply (lpRunSphSp_slots b x.pl.S)
  sep_apply (lp_free_split (h := b + 27 * x.pl.S) hSO)
  sep_step from (x.cStart, x.cEnd, x.inSide, x.inGap)
  rw [← hports]
  have hΓoL : (x.Γos.getD (3 * x.pl.n + 1) []).length ≤ x.pl.S := by rw [← hΓo]; exact hSo
  sep_apply (lp_free_split (h := b + 3 * x.pl.S) hΓoL)
  sep_step from (x.Γos, 3 * x.pl.n + 1)
  rw [← hΓo]
  sep_step from x.pl
  simp only [lpRunSphPeelTabs]
  sep_step
  sep_step
  -- the copies
  have hcl1 : x.pl.sp.cells.length + 1 ≤ x.pl.S := (hlv 0 (by wr_omega)).hSC
  have hfaL := x.pl.sp_faceAs_length
  have hoffL : (csrListOffs x.pl.Γs).length = 3 * x.pl.n + 3 := by simp [csrListOffs, hΓs]
  sep_apply (lp_free_split (h := b + 28 * x.pl.S) hSE)
  sep_apply (lp_free_split (h := b + 29 * x.pl.S)
    (show x.pl.sp.faceAs.length ≤ x.pl.S by wr_omega))
  sep_apply (lp_free_split (h := b + 30 * x.pl.S)
    (show (csrListOffs x.pl.Γs).length ≤ x.pl.S by wr_omega))
  sep_apply (show Assn.list (b + 9 * x.pl.S) (mapT0Table x.pl.sp.M.toMap) *
      Assn.list (b + 10 * x.pl.S) (mapT1Table x.pl.sp.M.toMap) *
      Assn.list (b + 11 * x.pl.S) (mapT2Table x.pl.sp.M.toMap) *
      Assn.list (b + 12 * x.pl.S) (nodeMapLabEnc x.pl.sp.M) =
    lpRunSphMapTabs x.pl.sp.M (b + 9 * x.pl.S) (b + 10 * x.pl.S) (b + 11 * x.pl.S)
      (b + 12 * x.pl.S) from rfl)
  sep_step from (⟨x.pl.sp.M, x.pl.sp.faceAs, csrListOffs x.pl.Γs, x.pl.S⟩ : LpRunSphCopyIn)
  -- the masks of the levels
  have hΓL := x.pl.sp_Γ_length
  have hΓFL := x.pl.sp_Γ_flatten_length
  have hDL : x.pl.sp.D = x.pl.Ds := x.pl.sp_D
  sep_apply (show Assn.list (b + 30 * x.pl.S) (csrListOffs x.pl.Γs) =
    Assn.list (b + 30 * x.pl.S) (csrListOffs x.pl.sp.Γ) by rw [x.pl.sp_gam_offs])
  sep_apply (show lpRunSphDTabs x.pl.Ds pDVF pDVO pDEF pDEO =
    lpRunSphDTabs x.pl.sp.D pDVF pDVO pDEF pDEO by rw [hDL])
  simp only [lpRunSphMapTabs]
  sep_apply (lpRunSphSp_lvTabs x.pl.sp.M x.pl.sp.fOpen x.pl.sp.cells x.pl.sp.faceAs x.pl.sp.Γ
    x.pl.sp.D x.pl.G.n x.pl.G.m x.pl.S b (b + 30 * x.pl.S) pDVF pDVO pDEF pDEO)
  have hlv' : ∀ j < 3 * x.pl.n + 2, LpRunSphLvIn.Ok (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn) j := hlv
  have hfits : LpRunSphLvFits (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn) w (b + 9 * x.pl.S) (b + 20 * x.pl.S)
      (b + 15 * x.pl.S) (b + 25 * x.pl.S) (b + 30 * x.pl.S) pDVF pDVO pDEF pDEO := by
    simp only [LpRunSphLvFits, hDL, hΓL, hΓFL]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> wr_omega
  sep_step from ((⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn), 3 * x.pl.n + 2)
  -- the masks in the forms of the sphere
  have hsp := x.pl.sp_eq
  sep_apply (show Assn.list pInV (LpRunSphLvIn.flat (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).inV (3 * x.pl.n + 2)) =
      Assn.list pInV x.pl.sp.insideV.flatten by
    rw [lpRunSph_insideV hsp x.pl.hout hfo x.pl.S]; rfl)
  sep_apply (show Assn.list pInE (LpRunSphLvIn.flat (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).inE (3 * x.pl.n + 2)) =
      Assn.list pInE x.pl.sp.insideE.flatten by
    rw [lpRunSph_insideE hsp x.pl.hout hfo x.pl.S]; rfl)
  sep_apply (lpRunSphSp_split (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).cV x.pl.G.n pCV (3 * x.pl.n + 1) (3 * x.pl.n + 2) (by wr_omega)
    (fun j => LpRunSphLvIn.cV_length _ j))
  sep_apply (lpRunSphSp_split (⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).cE x.pl.G.m pCE (3 * x.pl.n + 1) (3 * x.pl.n + 2) (by wr_omega)
    (fun j => LpRunSphLvIn.cE_length _ j))
  sep_apply (show Assn.list (pCV + (3 * x.pl.n + 1) * x.pl.G.n) ((⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).cV (3 * x.pl.n + 1)) =
      Assn.list (pCV + (3 * x.pl.n + 1) * x.pl.G.n) x.pl.sp.coreV by
    rw [lpRunSph_coreV hsp x.pl.hout hfo hcl x.pl.S]; rfl)
  sep_apply (show Assn.list (pCE + (3 * x.pl.n + 1) * x.pl.G.m) ((⟨x.pl.sp.M, x.pl.sp.fOpen,
      x.pl.sp.cells, x.pl.sp.faceAs, x.pl.sp.Γ, x.pl.sp.D, x.pl.G.n, x.pl.G.m, x.pl.S⟩ :
      LpRunSphLvIn).cE (3 * x.pl.n + 1)) =
      Assn.list (pCE + (3 * x.pl.n + 1) * x.pl.G.m) x.pl.sp.coreE by
    rw [lpRunSph_coreE hsp x.pl.hout hfo x.pl.S]; rfl)
  sep_run
  all_goals simp only [lpRunSphInTabs, lpRunSphDTabs, lpRunSphTabs, LpRunSphIn.ptrs,
    lpRunSphMapTabs, lpRunSphLvTabs, hDL, x.pl.sp_gam_offs, x.pl.sp_face, x.pl.sp_ports]
  all_goals sep_entail

end MinorDecomp
