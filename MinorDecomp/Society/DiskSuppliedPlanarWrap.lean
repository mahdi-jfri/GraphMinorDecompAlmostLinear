module

public import MinorDecomp.Society.DiskSuppliedPlanar
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (`Disk`, supplied `B`) — Planar branch wrapper

Implements `diskSuppliedPlanarWrap`: unpacks the sub-pointers inside `diskPiecesAllAssn`, invokes
`diskSuppliedPlanar`, and collapses `[buf, buf + diskPiecesSpace G.n G.m)` back into an
`Assn.block`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

/-- Wrapper for the planar branch of `diskSuppliedMain`: computes the sub-pointers inside
`diskPiecesAllAssn`, invokes `diskSuppliedPlanar`, and collapses `[buf, ...)` into an
`Assn.block`. -/
wram_def diskSuppliedPlanarWrap (planarP : ℕ)
    (n, m, omPtr, omLen, buf, h2, nB, mB, numC, p0Buf, mH, m0, scr, outPtr) {
  ovPtr := h2 + 2 + m + m
  oePtr := ovPtr + n
  er := h2 + 2 + 3 * m + 2 * n
  h4 := er + n
  no := h4 + n
  nl := no + n + 1
  h5 := h4 + 4 * n + 2 * m + 2
  vO := h5 + n + n
  vL := vO + numC + 2
  eO := vL + n + m + m
  eL := eO + numC + 2
  outEnd := planarP(p0Buf, mH, nB, m0, omPtr, omLen,
                    h2, mB, ovPtr, oePtr, no, nl, numC, er, vO, vL, eO, eL, scr, outPtr)
  return outEnd
}

def diskSuppliedPlanarWrapSpec (w : ℕ) :
    Spec (Society × Finset ℕ × List ℕ × ℕ × List ℕ × (ℕ → List ℕ) ×
          List ℕ × List ℕ × List ℕ × Graph × Graph × PosRot × RotationSystem ×
          List ℕ × (ℕ → Option ℕ)) where
  pre := fun (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx) args =>
    ⨆ (omPtr : ℕ) (buf : ℕ) (p0Buf : ℕ) (scr : ℕ) (outPtr : ℕ),
    let h2 := buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m))
    ⌜args = [S.graph.n, S.graph.m, omPtr, S.sites.length, buf, h2, C_B.n, C_B.m, numC,
             p0Buf, H_test.m, P_0.m, scr, outPtr] ∧
      DiskSuppliedPlanarPure S B M_B numC L N origV origE embR C_B H_test P_0 R_rot kept eIdx ∧
      start N numC ≤ S.graph.m + S.graph.m ∧
      omPtr + S.sites.length < 2 ^ w ∧
      buf + (13 * S.graph.n + 12 * S.graph.m + 9) + 4 < 2 ^ w ∧
      p0Buf + (2 * C_B.n + 11 * H_test.m + 5) < 2 ^ w ∧
      scr + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w ∧
      outPtr + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w ∧
      4 * P_0.m + 4 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
    Assn.list omPtr S.sites *
    diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR *
    posRotBufAssn p0Buf C_B.n H_test.m P_0 *
    Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.free outPtr (diskOutCap S.graph.n S.graph.m)
  post := fun (S, B, _M_B, numC, _L, _N, _origV, _origE, _embR, C_B, H_test, P_0, _R_rot, _kept, _eIdx) args v =>
    ⨆ (omPtr : ℕ) (buf : ℕ) (p0Buf : ℕ) (scr : ℕ) (outPtr : ℕ) (R : Rendition),
    let h2 := buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m))
    ⌜args = [S.graph.n, S.graph.m, omPtr, S.sites.length, buf, h2, C_B.n, C_B.m, numC,
             p0Buf, H_test.m, P_0.m, scr, outPtr] ∧
      v = outPtr + R.encode.length ∧
      R.encode.length ≤ diskOutCap S.graph.n S.graph.m ∧
      DiskSuppliedResult S B (some R)⌝ *
    Assn.list omPtr S.sites *
    Assn.block buf (diskPiecesSpace S.graph.n S.graph.m) *
    Assn.block p0Buf (p0BufSpace C_B.n H_test.m) *
    Assn.block scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m) *
    Assn.list outPtr R.encode *
    Assn.free (outPtr + R.encode.length) (diskOutCap S.graph.n S.graph.m - R.encode.length)

private lemma diskPlanarWrap_unpack {buf h2 ovPtr oePtr er h4 no nl h5 vO vL eO eL : ℕ}
    {G C_B : Graph} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} {origV origE embR : List ℕ}
    (hh2 : h2 = buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
    (hov : ovPtr = h2 + 1 + 1 + (G.m + G.m))
    (hoe : oePtr = ovPtr + G.n)
    (her : er = h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n))
    (hh4 : h4 = er + G.n)
    (hno : no = h4 + G.n)
    (hnl : nl = no + G.n + 1)
    (hh5 : h5 = h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1))
    (hvO : vO = h5 + (G.n + G.n))
    (hvL : vL = vO + numC + 2)
    (heO : eO = vO + (numC + 1 + 1 + G.n) + (G.m + G.m))
    (heL : eL = eO + numC + 2) :
    diskPiecesAllAssn buf G C_B numC L N origV origE embR =
      Assn.list h2 C_B.encode *
      Assn.list er embR *
      Assn.adj no nl numC N *
      Assn.list ovPtr origV *
      Assn.list oePtr origE *
      Assn.adj vO vL numC (pieceVerts L G.n numC) *
      Assn.adj eO eL numC (pieceEdgeIds G L numC) *
      diskPiecesRestAssn buf G C_B numC L N origV origE := by
  subst hh2 hov hoe her hh4 hno hnl hh5 hvO hvL heO heL
  exact diskPiecesAllAssn_unpack buf G C_B numC L N origV origE embR

private lemma diskPlanarWrap_repack {buf h2 ovPtr oePtr er h4 no nl h5 vO vL eO eL : ℕ}
    {G C_B : Graph} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ} {origV origE embR : List ℕ}
    (hh2 : h2 = buf + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
    (hov : ovPtr = h2 + 1 + 1 + (G.m + G.m))
    (hoe : oePtr = ovPtr + G.n)
    (her : er = h2 + (1 + 1 + (G.m + G.m) + G.n + G.m + G.n))
    (hh4 : h4 = er + G.n)
    (hno : no = h4 + G.n)
    (hnl : nl = no + G.n + 1)
    (hh5 : h5 = h4 + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1))
    (hvO : vO = h5 + (G.n + G.n))
    (hvL : vL = vO + numC + 2)
    (heO : eO = vO + (numC + 1 + 1 + G.n) + (G.m + G.m))
    (heL : eL = eO + numC + 2)
    (hmB_le : C_B.m ≤ G.m) (hnB_le : origV.length ≤ G.n) (hoe_le : origE.length ≤ G.m)
    (hemb_len : embR.length = G.n) (hL_len : L.length = G.n) (hnumC_le : numC ≤ G.n)
    (hstartN : start N numC ≤ G.m + G.m) :
    Assn.list h2 C_B.encode *
    Assn.list er embR *
    Assn.adj no nl numC N *
    Assn.list ovPtr origV *
    Assn.list oePtr origE *
    Assn.adj vO vL numC (pieceVerts L G.n numC) *
    Assn.adj eO eL numC (pieceEdgeIds G L numC) *
    diskPiecesRestAssn buf G C_B numC L N origV origE ≤
    Assn.block buf (diskPiecesSpace G.n G.m) := by
  rw [← diskPlanarWrap_unpack hh2 hov hoe her hh4 hno hnl hh5 hvO hvL heO heL]
  exact diskPiecesAllAssn_le_block hmB_le hnB_le hoe_le hemb_len hL_len hnumC_le hstartN

private abbrev diskPlanarWrapNames : List String :=
  ["n", "m", "omPtr", "omLen", "buf", "h2", "nB", "mB", "numC", "p0Buf", "mH", "m0", "scr", "outPtr",
   "ovPtr", "oePtr", "er", "h4", "no", "nl", "h5", "vO", "vL", "eO", "eL", "outEnd"]

private theorem diskSuppliedPlanarWrap_tail {w : ℕ} {p : Program} {planarP : ℕ}
    {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {origV origE embR : List ℕ} {C_B H_test : Graph} {P_0 : PosRot} {R_rot : RotationSystem}
    {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    {omPtr buf h2 p0Buf scr outPtr ovPtr oePtr er h4 no nl h5 vO vL eO eL : ℕ}
    {c0 : ℤ}
    (hw1 : 1 < 2 ^ w)
    (hplanar : Meets w p planarP ((diskSuppliedPlanarSpec w).withCost fun x _ =>
      136000 * (x.1.size + 1)))
    (hpure : DiskSuppliedPlanarPure S B M_B numC L N origV origE embR C_B H_test P_0 R_rot kept eIdx)
    (hstartN : start N numC ≤ S.graph.m + S.graph.m)
    (homP : omPtr + S.sites.length < 2 ^ w)
    (hbuf_hi : buf + (13 * S.graph.n + 12 * S.graph.m + 9) + 4 < 2 ^ w)
    (hp0_hi : p0Buf + (2 * C_B.n + 11 * H_test.m + 5) < 2 ^ w)
    (hscr : scr + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w)
    (hout : outPtr + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w)
    (h4m : 4 * P_0.m + 4 < 2 ^ w) (hw6 : 6 < 2 ^ w)
    (hh2V : h2 = buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)))
    (hovPtrV : ovPtr = h2 + 1 + 1 + (S.graph.m + S.graph.m))
    (hoePtrV : oePtr = ovPtr + S.graph.n)
    (herV : er = h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n))
    (hh4V : h4 = er + S.graph.n)
    (hnoV : no = h4 + S.graph.n)
    (hnlV : nl = no + S.graph.n + 1)
    (hh5V : h5 = h4 + (S.graph.n + (S.graph.n + 1) + (S.graph.m + S.graph.m) + S.graph.n + S.graph.n + 1))
    (hvOV : vO = h5 + (S.graph.n + S.graph.n))
    (hvLV : vL = vO + numC + 2)
    (heOV : eO = vO + (numC + 1 + 1 + S.graph.n) + (S.graph.m + S.graph.m))
    (heLV : eL = eO + numC + 2)
    (hc0 : (136000 * (S.size + 1) + 50 : ℤ) ≤ c0) :
    SE w p diskPlanarWrapNames
      [S.graph.n, S.graph.m, omPtr, S.sites.length, buf, h2, C_B.n, C_B.m, numC,
       p0Buf, H_test.m, P_0.m, scr, outPtr, ovPtr, oePtr, er, h4, no, nl, h5, vO, vL, eO, eL, 0]
      c0
      [Assn.list omPtr S.sites,
       diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR,
       posRotBufAssn p0Buf C_B.n H_test.m P_0,
       Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m),
       Assn.free outPtr (diskOutCap S.graph.n S.graph.m)]
      (Stmt.seq
        (Stmt.call 25 planarP
          [Expr.reg 9, Expr.reg 10, Expr.reg 6, Expr.reg 11, Expr.reg 2, Expr.reg 3,
           Expr.reg 5, Expr.reg 7, Expr.reg 14, Expr.reg 15, Expr.reg 18, Expr.reg 19,
           Expr.reg 8, Expr.reg 16, Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 24,
           Expr.reg 12, Expr.reg 13])
        (Stmt.ret (Expr.reg 25)))
      (fun o _ =>
        ((diskSuppliedPlanarWrapSpec w).withCost fun x _ => 136500 * (x.1.size + 1)).post
          (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
          [S.graph.n, S.graph.m, omPtr, S.sites.length, buf,
            buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)),
            C_B.n, C_B.m, numC, p0Buf, H_test.m, P_0.m, scr, outPtr] o.value) := by
  have _ := hw1
  have hnB_le : origV.length ≤ S.graph.n := by rw [hpure.horigV]; exact Wram.subOrigV_length_le S.graph.n _
  have hoe_le : origE.length ≤ S.graph.m := by rw [hpure.horigE]; exact Wram.subOrigE_length_le ..
  have hmB_le : C_B.m ≤ S.graph.m := by
    rw [hpure.hCB, show (Wram.inducedGraph S.graph M_B).m = (Wram.inducedOrigE S.graph M_B).length from Wram.subGraph_m ..]
    exact Wram.subOrigE_length_le ..
  have hemb_len : embR.length = S.graph.n := by rw [hpure.hembR]; exact length_embRListStep ..
  have hnumC_le : numC ≤ S.graph.n := hpure.hComp.2.1
  have hL_len : L.length = S.graph.n := hpure.hComp.1
  sep_apply (diskPlanarWrap_unpack hh2V hovPtrV hoePtrV herV hh4V hnoV hnlV hh5V hvOV hvLV heOV heLV)
  have hvStart : start (pieceVerts L S.graph.n numC) numC ≤ S.graph.n :=
    pieceVerts_start_le L S.graph.n numC
  have heStart : start (pieceEdgeIds S.graph L numC) numC ≤ S.graph.m :=
    pieceEdgeIds_start_le S.graph L numC
  have hsp_er : er + embR.length < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, herV, hemb_len]
  have hsp_c : h2 + 2 + 2 * C_B.m < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, hmB_le]
  have hsp_ov : ovPtr + origV.length < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, hovPtrV, hnB_le]
  have hsp_oe : oePtr + origE.length < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, hovPtrV, hoePtrV, hoe_le]
  have hsp_vO : vO + numC + 1 < 2 ^ w := by wr_linarith only [hbuf_hi, hh2V, herV, hh4V, hh5V, hvOV, hnumC_le]
  have hsp_vL : vL + start (pieceVerts L S.graph.n numC) numC < 2 ^ w := by
    wr_linarith only [hbuf_hi, hh2V, herV, hh4V, hh5V, hvOV, hvLV, hnumC_le, hvStart]
  have hsp_eO : eO + numC + 1 < 2 ^ w := by
    wr_linarith only [hbuf_hi, hh2V, herV, hh4V, hh5V, hvOV, heOV, hnumC_le]
  have hsp_eL : eL + start (pieceEdgeIds S.graph L numC) numC < 2 ^ w := by
    wr_linarith only [hbuf_hi, hh2V, herV, hh4V, hh5V, hvOV, heOV, heLV, hnumC_le, heStart]
  have hsp_outCap : diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w := by wr_linarith only [hout]
  sep_step from (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
    with _ hR_len_le hR_val
  clear hplanar hpure hsp_er hsp_c hsp_ov hsp_oe hsp_vO hsp_vL hsp_eO hsp_eL hsp_outCap hvStart heStart
  sep_apply (diskPlanarWrap_repack hh2V hovPtrV hoePtrV herV hh4V hnoV hnlV hh5V hvOV hvLV heOV heLV
    hmB_le hnB_le hoe_le hemb_len hL_len hnumC_le hstartN)
  clear hovPtrV hoePtrV herV hh4V hnoV hnlV hh5V hvOV hvLV heOV heLV
  subst hh2V
  sep_step -- return outEnd

private theorem diskSuppliedPlanarWrap_mid {w : ℕ} {p : Program} {planarP : ℕ}
    {S : Society} {B : Finset ℕ} {M_B : List ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    {origV origE embR : List ℕ} {C_B H_test : Graph} {P_0 : PosRot} {R_rot : RotationSystem}
    {kept : List ℕ} {eIdx : ℕ → Option ℕ}
    {omPtr buf h2 p0Buf scr outPtr ovPtr oePtr er h4 no nl : ℕ}
    {c0 : ℤ}
    (hw1 : 1 < 2 ^ w)
    (hplanar : Meets w p planarP ((diskSuppliedPlanarSpec w).withCost fun x _ =>
      136000 * (x.1.size + 1)))
    (hpure : DiskSuppliedPlanarPure S B M_B numC L N origV origE embR C_B H_test P_0 R_rot kept eIdx)
    (hstartN : start N numC ≤ S.graph.m + S.graph.m)
    (homP : omPtr + S.sites.length < 2 ^ w)
    (hbuf_hi : buf + (13 * S.graph.n + 12 * S.graph.m + 9) + 4 < 2 ^ w)
    (hp0_hi : p0Buf + (2 * C_B.n + 11 * H_test.m + 5) < 2 ^ w)
    (hscr : scr + diskPlanScrSpace P_0.n P_0.m numC C_B.m + 4 < 2 ^ w)
    (hout : outPtr + diskOutCap S.graph.n S.graph.m + 4 < 2 ^ w)
    (h4m : 4 * P_0.m + 4 < 2 ^ w) (hw6 : 6 < 2 ^ w)
    (hh2V : h2 = buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)))
    (hovPtrV : ovPtr = h2 + 1 + 1 + (S.graph.m + S.graph.m))
    (hoePtrV : oePtr = ovPtr + S.graph.n)
    (herV : er = h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n))
    (hh4V : h4 = er + S.graph.n)
    (hnoV : no = h4 + S.graph.n)
    (hnlV : nl = no + S.graph.n + 1)
    (hc0 : (136000 * (S.size + 1) + 200 : ℤ) ≤ c0) :
    SE w p diskPlanarWrapNames
      [S.graph.n, S.graph.m, omPtr, S.sites.length, buf, h2, C_B.n, C_B.m, numC,
       p0Buf, H_test.m, P_0.m, scr, outPtr, ovPtr, oePtr, er, h4, no, nl, 0, 0, 0, 0, 0, 0]
      c0
      [Assn.list omPtr S.sites,
       diskPiecesAllAssn buf S.graph C_B numC L N origV origE embR,
       posRotBufAssn p0Buf C_B.n H_test.m P_0,
       Assn.free scr (diskPlanScrSpace P_0.n P_0.m numC C_B.m),
       Assn.free outPtr (diskOutCap S.graph.n S.graph.m)]
      (Stmt.seq
        (Stmt.assign 20 (.bin .add (.bin .add (.bin .add (.reg 17) (.bin .mul (.const 4) (.reg 0))) (.bin .mul (.const 2) (.reg 1))) (.const 2)))
        (Stmt.seq
          (Stmt.assign 21 (.bin .add (.bin .add (.reg 20) (.reg 0)) (.reg 0)))
          (Stmt.seq
            (Stmt.assign 22 (.bin .add (.bin .add (.reg 21) (.reg 8)) (.const 2)))
            (Stmt.seq
              (Stmt.assign 23 (.bin .add (.bin .add (.bin .add (.reg 22) (.reg 0)) (.reg 1)) (.reg 1)))
              (Stmt.seq
                (Stmt.assign 24 (.bin .add (.bin .add (.reg 23) (.reg 8)) (.const 2)))
                (Stmt.seq
                  (Stmt.call 25 planarP
                    [Expr.reg 9, Expr.reg 10, Expr.reg 6, Expr.reg 11, Expr.reg 2, Expr.reg 3,
                     Expr.reg 5, Expr.reg 7, Expr.reg 14, Expr.reg 15, Expr.reg 18, Expr.reg 19,
                     Expr.reg 8, Expr.reg 16, Expr.reg 21, Expr.reg 22, Expr.reg 23, Expr.reg 24,
                     Expr.reg 12, Expr.reg 13])
                  (Stmt.ret (Expr.reg 25))))))))
      (fun o _ =>
        ((diskSuppliedPlanarWrapSpec w).withCost fun x _ => 136500 * (x.1.size + 1)).post
          (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
          [S.graph.n, S.graph.m, omPtr, S.sites.length, buf,
            buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)),
            C_B.n, C_B.m, numC, p0Buf, H_test.m, P_0.m, scr, outPtr] o.value) := by
  have _ := hw1
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      ((diskSuppliedPlanarWrapSpec w).withCost fun x _ => 136500 * (x.1.size + 1)).post
        (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
        [S.graph.n, S.graph.m, omPtr, S.sites.length, buf,
          buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)),
          C_B.n, C_B.m, numC, p0Buf, H_test.m, P_0.m, scr, outPtr] o.value) = postFn
  have hnumC_le : numC ≤ S.graph.n := hpure.hComp.2.1
  obtain ⟨h5V, hh5V⟩ : ∃ x, x = h4 + (S.graph.n + (S.graph.n + 1) + (S.graph.m + S.graph.m) + S.graph.n + S.graph.n + 1) := ⟨_, rfl⟩
  obtain ⟨vOV, hvOV⟩ : ∃ x, x = h5V + (S.graph.n + S.graph.n) := ⟨_, rfl⟩
  obtain ⟨vLV, hvLV⟩ : ∃ x, x = vOV + numC + 2 := ⟨_, rfl⟩
  obtain ⟨eOV, heOV⟩ : ∃ x, x = vOV + (numC + 1 + 1 + S.graph.n) + (S.graph.m + S.graph.m) := ⟨_, rfl⟩
  obtain ⟨eLV, heLV⟩ : ∃ x, x = eOV + numC + 2 := ⟨_, rfl⟩
  sep_step; have hh5_eq : h5 = h5V := by wr_linarith only [hh5, hh5V]
  subst hh5_eq; clear hh5
  sep_step; have hvO_eq : vO = vOV := by wr_linarith only [hvO, hvOV]
  subst hvO_eq; clear hvO
  sep_step; have hvL_eq : vL = vLV := by wr_linarith only [hvL, hvLV]
  subst hvL_eq; clear hvL
  sep_step; have heO_eq : eO = eOV := by wr_linarith only [heO, hvLV, heOV]
  subst heO_eq; clear heO
  sep_step; have heL_eq : eL = eLV := by wr_linarith only [heL, heLV]
  subst heL_eq; clear heL
  subst hPost
  refine diskSuppliedPlanarWrap_tail hw1 hplanar hpure hstartN homP hbuf_hi hp0_hi
    hscr hout h4m hw6 hh2V hovPtrV hoePtrV herV hh4V hnoV hnlV hh5V hvOV hvLV heOV heLV ?_
  wr_linarith only [hc0]

theorem diskSuppliedPlanarWrap_meets {w : ℕ} {p : Program} {f planarP : ℕ}
    (hproc : p.procs[f]? = some (diskSuppliedPlanarWrap planarP))
    (hplanar : Meets w p planarP ((diskSuppliedPlanarSpec w).withCost fun x _ =>
      136000 * (x.1.size + 1))) :
    Meets w p f ((diskSuppliedPlanarWrapSpec w).withCost fun x _ => 136500 * (x.1.size + 1)) := by
  sep_enter ⟨S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx⟩ with
    hpure hstartN homP hbuf_hi hp0_hi hscr hout h4m hw6
  generalize hPost :
    (fun (o : Outcome) (_ : Regs) =>
      ((diskSuppliedPlanarWrapSpec w).withCost fun x _ => 136500 * (x.1.size + 1)).post
        (S, B, M_B, numC, L, N, origV, origE, embR, C_B, H_test, P_0, R_rot, kept, eIdx)
        [S.graph.n, S.graph.m, omPtr, S.sites.length, buf,
          buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)),
          C_B.n, C_B.m, numC, p0Buf, H_test.m, P_0.m, scr, outPtr] o.value) = postFn
  obtain ⟨h2, hh2V⟩ : ∃ x, x = buf + (S.graph.n + 1 + (S.graph.m + S.graph.m) + (S.graph.m + S.graph.m)) := ⟨_, rfl⟩
  rw [← hh2V]
  obtain ⟨ovPtrV, hovPtrV⟩ : ∃ x, x = h2 + 1 + 1 + (S.graph.m + S.graph.m) := ⟨_, rfl⟩
  obtain ⟨oePtrV, hoePtrV⟩ : ∃ x, x = ovPtrV + S.graph.n := ⟨_, rfl⟩
  obtain ⟨erV, herV⟩ : ∃ x, x = h2 + (1 + 1 + (S.graph.m + S.graph.m) + S.graph.n + S.graph.m + S.graph.n) := ⟨_, rfl⟩
  obtain ⟨h4V, hh4V⟩ : ∃ x, x = erV + S.graph.n := ⟨_, rfl⟩
  obtain ⟨noV, hnoV⟩ : ∃ x, x = h4V + S.graph.n := ⟨_, rfl⟩
  obtain ⟨nlV, hnlV⟩ : ∃ x, x = noV + S.graph.n + 1 := ⟨_, rfl⟩
  sep_step; have hov_eq : ovPtr = ovPtrV := by wr_linarith only [hovPtr, hovPtrV]
  subst hov_eq; clear hovPtr
  sep_step; have hoe_eq : oePtr = oePtrV := by wr_linarith only [hoePtr, hoePtrV]
  subst hoe_eq; clear hoePtr
  sep_step; have her_eq : er = erV := by wr_linarith only [her, herV]
  subst her_eq; clear her
  sep_step; have hh4_eq : h4 = h4V := by wr_linarith only [hh4, hh4V]
  subst hh4_eq; clear hh4
  sep_step; have hno_eq : no = noV := by wr_linarith only [hno, hnoV]
  subst hno_eq; clear hno
  sep_step; have hnl_eq : nl = nlV := by wr_linarith only [hnl, hnlV]
  subst hnl_eq; clear hnl
  subst hPost
  refine diskSuppliedPlanarWrap_mid (by wr_omega) hplanar hpure hstartN homP hbuf_hi hp0_hi
    hscr hout h4m hw6 hh2V hovPtrV hoePtrV herV hh4V hnoV hnlV ?_
  wr_omega

end MinorDecomp
