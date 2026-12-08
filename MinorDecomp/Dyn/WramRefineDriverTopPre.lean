module

public import MinorDecomp.Dyn.WramRefineDriverTopMath
import MinorDecomp.Wram.FastArithHook

/-!
# The pieces of the memory of `refRefine`

`refRefine` gets the arrays of the dynamic structure (`DynTDCoreHeap`), a zero prefix of
`2 (n + cap)` words and `refRefineScrWords M k n` words of scratch. This file cuts these into the
pieces that the stages own, and puts them back together at the end.

* `refCoreHeap_split`: the header, the eight arrays that the front and the middle read, the
  other arrays as one atom `refCoreIdle`, and the accept table. `refCoreHeap_fixed` gives
  `DynTDCoreHeap` for the new header of the back.
* `refZero_split`: the four zero arrays of the prefix.
* `refFixed_split` and `refZone1_split`, `refZone2_split`, `refZone3_split`: the three parts of
  the fixed zone (`refFixedWords`) and the arrays in each part.
* `refZone1_le`, `refZone2_le`, `refZone3_le`, `refVar_le`: at the end, each part is a block
  again.
* `refLayout_fits`: the sums of the layout fit in a word.

The lemmas take the addresses of the arrays as variables, with the equations that the program
computes them by, so that the addresses stay short.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep MinorDecomp.Mso

section RefTopPre

/-! ## The arrays of the dynamic structure -/

/-- The arrays of the dynamic structure that the front and the middle do not use. -/
def refCoreIdle {numColors : ℕ} (h : DynHdr) (a : DynTDArrays) (s : ColoredGraph numColors)
    (φ : MSO2Formula numColors) : Assn :=
  Assn.list h.pHeight a.height * Assn.list h.pSize a.size * Assn.list h.pCmp a.cmp *
    Assn.list h.pTop a.top * Assn.list h.pWitState a.witState *
    Assn.list h.pClCtx [h.cCl, h.ell_aut] *
    Assn.list h.pWitCtx (witCtxList (dynEllAut h.k) s.n numColors s.colorMask
      (witnessDTA (dynEllAut h.k) numColors φ)) *
    Assn.list h.pFree a.freeStack

variable {numColors : ℕ} {s : ColoredGraph numColors} {φ : MSO2Formula numColors}

/-- The arrays of the dynamic structure, cut into the header, the eight arrays that the front and
the middle read, the other arrays, and the accept table. -/
lemma refCoreHeap_split (b : ℕ) (h : DynHdr) (a : DynTDArrays) :
    DynTDCoreHeap b h a s φ =
      Assn.list b h.toList * Assn.list h.pPar a.par * Assn.list h.pLeft a.left *
        Assn.list h.pRight a.right * Assn.list h.pBagLen a.bagLen * Assn.list h.pBag a.bag *
        Assn.list h.pEdges a.edges * Assn.list h.pDep a.dep * Assn.list h.pClState a.clState *
        refCoreIdle h a s φ *
        Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) := by
  unfold DynTDCoreHeap refCoreIdle
  dsimp only
  ac_rfl

/-- For a new header `h'` with the fixed fields of `h`, the header, the arrays of the back and the
accept table are `DynTDCoreHeap` of `h'`. -/
lemma refCoreHeap_fixed {h h' : DynHdr} (hfix : h'.FixedEq h) (b : ℕ) (a : DynTDArrays) :
    Assn.list b h'.toList * refCoreArrays h a s φ *
        Assn.list h.pWitAcc (acceptTableList (witnessDTA (dynEllAut h.k) numColors φ)) =
      DynTDCoreHeap b h' a s φ := by
  obtain ⟨-, hk, -, hell, -, hcCl, -, -, -, -, -, -, -, hPar, hLeft, hRight, hBagLen, hBag,
    hEdges, hDep, hHeight, hSize, hCmp, hTop, hClState, hWitState, hClCtx, hWitCtx, hWitAcc,
    hFree, -, -, -⟩ := hfix
  unfold DynTDCoreHeap refCoreArrays
  dsimp only
  rw [hk, hell, hcCl, hPar, hLeft, hRight, hBagLen, hBag, hEdges, hDep, hHeight, hSize, hCmp, hTop,
    hClState, hWitState, hClCtx, hWitCtx, hWitAcc, hFree]
  ac_rfl

/-! ## The zero prefix -/

/-- The zero prefix holds four zero arrays: `cap`, `n`, `cap` and `n` words. -/
lemma refZero_split {p pInX pInBlk pMapV cap n : ℕ} (h1 : pInX = p + cap)
    (h2 : pInBlk = pInX + n) (h3 : pMapV = pInBlk + cap) :
    Assn.list p (List.replicate (2 * (n + cap)) 0) =
      Assn.list p (List.replicate cap 0) * Assn.list pInX (List.replicate n 0) *
        Assn.list pInBlk (List.replicate cap 0) * Assn.list pMapV (List.replicate n 0) := by
  subst h1 h2 h3
  rw [show 2 * (n + cap) = cap + n + cap + n by ring, List.replicate_add, List.replicate_add,
    List.replicate_add, Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_replicate, Nat.add_assoc]

/-! ## The fixed zone -/

/-- The scratch is the fixed zone and then the rest, from `pTabs` on. -/
lemma refScr_split {q pTabs F S : ℕ} (hT : pTabs = q + F) (hF : F ≤ S) :
    Assn.block q S = Assn.block q F * Assn.block pTabs (S - F) := by
  subst hT
  rw [← Assn.block_add, Nat.add_sub_cancel' hF]

/-- The fixed zone is its three parts. -/
lemma refFixed_split {q q₂ q₃ cap n bB : ℕ} (h₂ : q₂ = q + refZone1 cap n bB)
    (h₃ : q₃ = q₂ + refZone2 cap bB) :
    Assn.block q (refFixedWords cap n bB) =
      Assn.block q (refZone1 cap n bB) * Assn.block q₂ (refZone2 cap bB) *
        Assn.block q₃ (refZone3 cap n bB) := by
  subst h₂ h₃
  unfold refFixedWords
  rw [Assn.block_add, Assn.block_add, Nat.add_assoc]

/-- The arrays of the first part of the fixed zone. -/
lemma refZone1_split {q pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pRes cap n bB : ℕ}
    (h1 : pLens = q + cap) (h2 : pSelIdx = pLens + cap) (h3 : pLamIdx = pSelIdx + cap)
    (h4 : pVToX = pLamIdx + cap) (h5 : pCBag = pVToX + n) (h6 : pCfgZ = pCBag + cap * bB)
    (h7 : pRes = pCfgZ + 22) :
    Assn.block q (refZone1 cap n bB) =
      Assn.block q cap * Assn.block pLens cap * Assn.block pSelIdx cap * Assn.block pLamIdx cap *
        Assn.block pVToX n * Assn.block pCBag (cap * bB) * Assn.block pCfgZ 22 *
        Assn.block pRes 2 := by
  subst h1 h2 h3 h4 h5 h6 h7
  unfold refZone1
  simp only [Assn.block_add, Nat.add_assoc, mul_assoc]

/-- The arrays of the second part of the fixed zone. -/
lemma refZone2_split {q pOutHdr pCfg pStack pResM pScrM cap bB : ℕ}
    (h1 : pOutHdr = q + 3 * cap) (h2 : pCfg = pOutHdr + 9) (h3 : pStack = pCfg + 16)
    (h4 : pResM = pStack + cap) (h5 : pScrM = pResM + 3) :
    Assn.block q (refZone2 cap bB) =
      Assn.block q (3 * cap) * Assn.block pOutHdr 9 * Assn.block pCfg 16 *
        Assn.block pStack cap * Assn.block pResM 3 * Assn.block pScrM (2 * bB) := by
  subst h1 h2 h3 h4 h5
  unfold refZone2
  simp only [Assn.block_add, Nat.add_assoc, mul_assoc]

/-- The arrays of the third part of the fixed zone. -/
lemma refZone3_split {q pProf pXHdr pExp pBlk pCfgG pCompBuf pOrderOut pScrG cap n bB : ℕ}
    (h1 : pProf = q + n) (h2 : pXHdr = pProf + cap * (bB * bB)) (h3 : pExp = pXHdr + 9)
    (h4 : pBlk = pExp + cap) (h5 : pCfgG = pBlk + cap) (h6 : pCompBuf = pCfgG + 6)
    (h7 : pOrderOut = pCompBuf + cap) (h8 : pScrG = pOrderOut + cap) :
    Assn.block q (refZone3 cap n bB) =
      Assn.block q n * Assn.block pProf (cap * (bB * bB)) * Assn.block pXHdr 9 *
        Assn.block pExp cap * Assn.block pBlk cap * Assn.block pCfgG 6 *
        Assn.block pCompBuf cap * Assn.block pOrderOut cap *
        Assn.block pScrG (256 * (cap + 1) * (bB * bB + 1)) := by
  subst h1 h2 h3 h4 h5 h6 h7 h8
  unfold refZone3
  simp only [Assn.block_add, Nat.add_assoc, mul_assoc]

/-- A block is a shorter block and then the rest. -/
lemma refBlock_split {q a S : ℕ} (h : a ≤ S) :
    Assn.block q S = Assn.block q a * Assn.block (q + a) (S - a) := by
  rw [← Assn.block_add, Nat.add_sub_cancel' h]

/-- Two adjacent blocks are one block. -/
lemma refBlock_join {q a q' S : ℕ} (hq : q' = q + a) :
    Assn.block q a * Assn.block q' S = Assn.block q (a + S) := by
  subst hq
  rw [Assn.block_add]

/-! ## The parts as blocks again -/

/-- The first part of the fixed zone after the front. -/
lemma refZone1_le {q pLens pSelIdx pLamIdx pVToX pCBag pCfgZ pRes cap n bB : ℕ}
    {isAppF lamIdxF vToXF : List ℕ} {x y : ℕ}
    (h1 : pLens = q + cap) (h2 : pSelIdx = pLens + cap) (h3 : pLamIdx = pSelIdx + cap)
    (h4 : pVToX = pLamIdx + cap) (h5 : pCBag = pVToX + n) (h6 : pCfgZ = pCBag + cap * bB)
    (h7 : pRes = pCfgZ + 22) (hi : isAppF.length = cap) (hl : lamIdxF.length = cap)
    (hv : vToXF.length = n) :
    Assn.list q isAppF * Assn.block pLens cap * Assn.block pSelIdx cap *
        Assn.list pLamIdx lamIdxF * Assn.list pVToX vToXF * Assn.block pCBag (cap * bB) *
        Assn.block pCfgZ 22 * Assn.list pRes [x, y] ≤
      Assn.block q (refZone1 cap n bB) := by
  rw [refZone1_split h1 h2 h3 h4 h5 h6 h7]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.list_le_block hi) le_rfl) le_rfl) (Assn.list_le_block hl))
      (Assn.list_le_block hv)) le_rfl) le_rfl) (Assn.list_le_block rfl)

/-- The second part of the fixed zone after the middle. -/
lemma refZone2_le {q pOutHdr pCfg pStack pResM pScrM cap bB kW j : ℕ}
    {L hdL stk rs : List ℕ}
    (h1 : pOutHdr = q + 3 * cap) (h2 : pCfg = pOutHdr + 9) (h3 : pStack = pCfg + 16)
    (h4 : pResM = pStack + cap) (h5 : pScrM = pResM + 3) (hL : L.length = j) (hj : j ≤ 3 * kW)
    (hkW : kW ≤ cap) (hd : hdL.length = 9) (hs : stk.length = cap) (hr : rs.length = 3) :
    Assn.list q L * Assn.block (q + j) (3 * kW - j) * Assn.block (q + 3 * kW) (3 * cap - 3 * kW) *
        Assn.list pOutHdr hdL * Assn.block pCfg 16 * Assn.list pStack stk *
        Assn.list pResM rs * Assn.block pScrM (2 * bB) ≤
      Assn.block q (refZone2 cap bB) := by
  rw [refZone2_split h1 h2 h3 h4 h5]
  have e1 : Assn.list q L * Assn.block (q + j) (3 * kW - j) *
      Assn.block (q + 3 * kW) (3 * cap - 3 * kW) ≤ Assn.block q (3 * cap) :=
    calc _ ≤ Assn.block q j * Assn.block (q + j) (3 * kW - j) *
          Assn.block (q + 3 * kW) (3 * cap - 3 * kW) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hL) le_rfl) le_rfl
      _ = Assn.block q (3 * cap) := by
          rw [← Assn.block_add, Nat.add_sub_cancel' hj, ← Assn.block_add,
            Nat.add_sub_cancel' (by wr_omega : 3 * kW ≤ 3 * cap)]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le e1 (Assn.list_le_block hd)) le_rfl)
    (Assn.list_le_block hs)) (Assn.list_le_block hr)) le_rfl

/-- The third part of the fixed zone after the back. -/
lemma refZone3_le {q pProf pXHdr pExp pBlk pCfgG pCompBuf pOrderOut pScrG cap n bB Z : ℕ}
    {xs pf xh e bl : List ℕ}
    (h1 : pProf = q + n) (h2 : pXHdr = pProf + cap * (bB * bB)) (h3 : pExp = pXHdr + 9)
    (h4 : pBlk = pExp + cap) (h5 : pCfgG = pBlk + cap) (h6 : pCompBuf = pCfgG + 6)
    (h7 : pOrderOut = pCompBuf + cap) (h8 : pScrG = pOrderOut + cap)
    (hZ : Z = 256 * (cap + 1) * (bB * bB + 1)) (hx : xs.length ≤ n)
    (hp : pf.length = cap * (bB * bB)) (hh : xh.length = 9) (he : e.length = cap)
    (hb : bl.length = cap) :
    Assn.list q xs * Assn.block (q + xs.length) (n - xs.length) * Assn.list pProf pf *
        Assn.list pXHdr xh * Assn.list pExp e * Assn.list pBlk bl * Assn.block pCfgG 6 *
        Assn.block pCompBuf cap * Assn.block pOrderOut cap * Assn.block pScrG Z ≤
      Assn.block q (refZone3 cap n bB) := by
  rw [refZone3_split h1 h2 h3 h4 h5 h6 h7 h8, ← hZ]
  have e1 : Assn.list q xs * Assn.block (q + xs.length) (n - xs.length) ≤ Assn.block q n :=
    calc _ ≤ Assn.block q xs.length * Assn.block (q + xs.length) (n - xs.length) :=
          Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
      _ = Assn.block q n := by rw [← Assn.block_add, Nat.add_sub_cancel' hx]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le e1 (Assn.list_le_block hp))
        (Assn.list_le_block hh)) (Assn.list_le_block he)) (Assn.list_le_block hb)) le_rfl)
    le_rfl) le_rfl) le_rfl

/-- The arrays of `D_s` fill `4 capOut + capOut ℓ` words. -/
lemma rcOutArraysAssn_le_block {p capOut ell : ℕ} {out : RcOutTD}
    (h1 : out.outPar.length = capOut) (h2 : out.outLeft.length = capOut)
    (h3 : out.outRight.length = capOut) (h4 : out.outBL.length = capOut)
    (h5 : out.outBag.length = capOut * ell) :
    rcOutArraysAssn p capOut out ≤ Assn.block p (4 * capOut + capOut * ell) := by
  rw [rcOutArraysAssn_def, show 4 * capOut + capOut * ell =
    capOut + capOut + capOut + capOut + capOut * ell by ring]
  simp only [Assn.block_add, ← Nat.add_assoc]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block h1) (Assn.list_le_block h2))
    (Assn.list_le_block h3)) (Assn.list_le_block h4)) (Assn.list_le_block h5)

/-- The variable zone after the back: the words before `D_s`, the arrays of `D_s`, and the words
from their end `hp` on. -/
lemma refVar_le {pTabs pOutPar capOut ell hp R V : ℕ} {out : RcOutTD}
    (h1 : out.outPar.length = capOut) (h2 : out.outLeft.length = capOut)
    (h3 : out.outRight.length = capOut) (h4 : out.outBL.length = capOut)
    (h5 : out.outBag.length = capOut * ell) (hT : pTabs ≤ pOutPar)
    (hhp : hp = pOutPar + 4 * capOut + capOut * ell) (hV : hp + R = pTabs + V) :
    Assn.block pTabs (pOutPar - pTabs) * rcOutArraysAssn pOutPar capOut out *
        Assn.block hp R ≤ Assn.block pTabs V := by
  calc _ ≤ Assn.block pTabs (pOutPar - pTabs) *
        Assn.block pOutPar (4 * capOut + capOut * ell) * Assn.block hp R :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
          (rcOutArraysAssn_le_block h1 h2 h3 h4 h5)) le_rfl
    _ = Assn.block pTabs V := by
        have e : Assn.block pTabs V = Assn.block pTabs (pOutPar - pTabs) *
            Assn.block (pTabs + (pOutPar - pTabs)) (4 * capOut + capOut * ell) *
            Assn.block (pTabs + (pOutPar - pTabs) + (4 * capOut + capOut * ell)) R := by
          rw [← Assn.block_add, show pTabs + (pOutPar - pTabs) + (4 * capOut + capOut * ell) =
            pTabs + ((pOutPar - pTabs) + (4 * capOut + capOut * ell)) from Nat.add_assoc _ _ _,
            ← Assn.block_add]
          congr 1
          wr_omega
        rw [e, show pTabs + (pOutPar - pTabs) = pOutPar by wr_omega,
          show pOutPar + (4 * capOut + capOut * ell) = hp by wr_omega]

/-- The scratch of the expansion after `D_X`, and the words after the space of the expansion,
are the free words after `D_X`. -/
lemma refDXRest_join (hp ms bs R : ℕ) :
    Assn.block (hp + refExpandCap ms bs + refExpandCap ms bs + refExpandCap ms bs +
        refExpandCap ms bs + refExpandCap ms bs * bs + ms) (2 * (2 ^ (bs + 1) - 1)) *
      Assn.block (hp + refExpandSpace ms bs) R =
    Assn.block (hp + refDXWords ms bs) (2 * (2 ^ (bs + 1) - 1) + R) := by
  rw [Assn.block_add]
  unfold refDXWords refExpandSpace
  have e1 : hp + refExpandCap ms bs + refExpandCap ms bs + refExpandCap ms bs +
      refExpandCap ms bs + refExpandCap ms bs * bs + ms =
      hp + (4 * refExpandCap ms bs + refExpandCap ms bs * bs + ms) := by ring
  have e2 : hp + (4 * refExpandCap ms bs + refExpandCap ms bs * bs + ms +
      2 * (2 ^ (bs + 1) - 1)) =
      hp + (4 * refExpandCap ms bs + refExpandCap ms bs * bs + ms) + 2 * (2 ^ (bs + 1) - 1) := by
    ring
  rw [e1, e2]

/-! ## The sums of the layout -/

/-- The sums, products and numbers that the program `refRefine` forms when it lays out the
scratch at `pScr`, each less than `2 ^ ws`. The facts are the fields of a structure, so that a
search of the context for one of them does not unfold the others. The last summand of `all` is
the scratch of the graft, written as the program computes it. -/
structure RefLayoutFits (ws pScr cap n bB : ℕ) : Prop where
  all : pScr + cap + n + cap + n + cap + cap + cap + cap + n + cap * bB + 22 + 2 + 3 * cap + 9 +
    16 + cap + 3 + 2 * bB + n + cap * (bB * bB) + 9 + cap + cap + 6 + cap + cap +
    256 * ((cap + 1) * (bB * bB + 1)) < 2 ^ ws
  capB : cap * bB < 2 ^ ws
  cap3 : 3 * cap < 2 ^ ws
  bB2 : 2 * bB < 2 ^ ws
  bBsq : bB * bB < 2 ^ ws
  capBsq : cap * (bB * bB) < 2 ^ ws
  cap1 : cap + 1 < 2 ^ ws
  bBsq1 : bB * bB + 1 < 2 ^ ws
  prod : (cap + 1) * (bB * bB + 1) < 2 ^ ws
  prod256 : 256 * ((cap + 1) * (bB * bB + 1)) < 2 ^ ws
  c1 : 1 < 2 ^ ws
  c2 : 2 < 2 ^ ws
  c3 : 3 < 2 ^ ws
  c6 : 6 < 2 ^ ws
  c9 : 9 < 2 ^ ws
  c16 : 16 < 2 ^ ws
  c22 : 22 < 2 ^ ws
  c256 : 256 < 2 ^ ws

/-- The sums of the layout of `refRefine` fit in a word, when the zero prefix and the fixed zone
fit in the scratch. -/
lemma refLayout_fits {ws pScr cap n bB S : ℕ} (hF : refFixedWords cap n bB ≤ S)
    (hws : pScr + 2 * (n + cap) + 2 * (S + n + cap + 1) < 2 ^ ws) :
    RefLayoutFits ws pScr cap n bB := by
  unfold refFixedWords refZone1 refZone2 refZone3 at hF
  rw [Nat.mul_assoc 256] at hF
  have h1 : bB * bB + 1 ≤ (cap + 1) * (bB * bB + 1) := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h2 : cap + 1 ≤ (cap + 1) * (bB * bB + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  constructor <;> wr_omega

end RefTopPre

end MinorDecomp.Dyn
