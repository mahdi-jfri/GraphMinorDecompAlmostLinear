module

public import MinorDecomp.Lean.UpWLLemma101
public import MinorDecomp.Lean.UpWLInv
import MinorDecomp.Wram.FastArithHook

/-!
# The work areas of the loop of Main Lemma 4.4

Case 2 of the loop calls Lemma 10.1 (`kpLemma101`) and then a split, with many work arrays. The
loop keeps them as one bundle (`UpWd`): a descriptor of 43 words at `wdP` with the parameters
and the addresses (`UpWd.desc`), and the arrays (`UpWd.areas`). Three of the arrays hold zeros,
which Lemma 10.1 gives back as zeros. Their sizes are bounds in `k` and `s'` only: Lemma 10.1 on
`A = {e_t}` lists at most `2^{λ(A)} ≤ 2^{2k}` parts of at most `T` hyperedges each.

The assertion `UpWd.areasK` names the contents of the three arrays that pass from Lemma 10.1 to
the splits: the array of `A` and the parts (a first cell `a0` and the list `la` after it), the
array of the violator (`lm`), and the array of the ends of the parts (two cells and the list
`lf`). The contents of the other arrays are hidden.

Each call of Lemma 10.1 uses a tank of `2^{λ(A)} · bsz` words, which it does not give back. The
loop takes it from one long tank, `tk = 2^{2k} · bsz` words at a time (`tank_cut`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open SBDState DownWL

/-- **The work areas of the loop of Main Lemma 4.4**, and its parameters: the unbreakability
`s1 = s'` of the torsos of `P`, `k`, the bound `r = 2k` on the ranks, `T = 3 s'^r`, the sums
`sI = r T` and `sQ = r² T` of Lemma 9.6, the size `bsz` of the tank of one class and the size
`tk` of the tank of one call of Lemma 10.1, the bound `lim = 2^{2k} + 2` of the test of Case 1,
the cell `frP` of the next free word of the tank, and the addresses of the arrays of Lemma 10.1
(as in `kpLemma101Spec`) and of the splits. The programs read them from a descriptor of 43
words in this order (`UpWd.desc`). -/
structure UpWd where
  s1 : ℕ
  k : ℕ
  r : ℕ
  T : ℕ
  sI : ℕ
  sQ : ℕ
  bsz : ℕ
  tk : ℕ
  lim : ℕ
  frP : ℕ
  aP : ℕ
  bdAP : ℕ
  dP : ℕ
  xsP : ℕ
  zP : ℕ
  emAP : ℕ
  iP : ℕ
  emP : ℕ
  vOutP : ℕ
  bdOutP : ℕ
  hdrP : ℕ
  cP : ℕ
  cntP : ℕ
  mP : ℕ
  qP : ℕ
  outP : ℕ
  posP : ℕ
  bestP : ℕ
  resP : ℕ
  enP : ℕ
  offP : ℕ
  fP : ℕ
  tP : ℕ
  stP : ℕ
  hP : ℕ
  nodeOutP : ℕ
  gbP : ℕ
  tcP : ℕ
  mo1P : ℕ
  mo2P : ℕ
  ohP : ℕ
  o2P : ℕ
  om2P : ℕ

namespace UpWd

variable (wd : UpWd)

/-- `2^{2k}`, the bound on the number of parts of Lemma 10.1. -/
@[expose] def L : ℕ := 2 ^ (2 * wd.k)

/-- The bound `1 + 2^{2k} T` on the hyperedges of `A` and of the parts of Lemma 10.1. -/
@[expose] def AM : ℕ := 1 + wd.L * wd.T

/-- The size of the arrays of the boundaries in Lemma 7.4. -/
@[expose] def nrS : ℕ := wd.r * wd.AM + wd.k

/-- The size of the array of the indices in Lemma 7.4. -/
@[expose] def niS : ℕ := wd.AM + 2 * wd.T + 1

/-- The size of the arrays of the vertices in Lemma 7.4 and in the splits. -/
@[expose] def nvS : ℕ := wd.r * wd.niS

/-- The size of the output array of Lemma 7.4. -/
@[expose] def noS : ℕ := HGraph.chipTreeMaxNodes wd.s1 wd.k * (wd.T + 1)

/-- A bound on all sizes and parameters. -/
@[expose] def big : ℕ :=
  wd.AM + wd.T + wd.nrS + wd.niS + 2 * wd.nvS + wd.noS + wd.sI + wd.sQ + wd.s1 + wd.L + wd.k +
    wd.r

/-- The descriptor: the 43 fields in order. -/
@[expose] def desc : List ℕ :=
    [wd.s1, wd.k, wd.r, wd.T, wd.sI, wd.sQ, wd.bsz, wd.tk, wd.lim, wd.frP, wd.aP, wd.bdAP, wd.dP,
    wd.xsP, wd.zP, wd.emAP, wd.iP, wd.emP, wd.vOutP, wd.bdOutP, wd.hdrP, wd.cP, wd.cntP, wd.mP,
    wd.qP, wd.outP, wd.posP, wd.bestP, wd.resP, wd.enP, wd.offP, wd.fP, wd.tP, wd.stP, wd.hP,
    wd.nodeOutP, wd.gbP, wd.tcP, wd.mo1P, wd.mo2P, wd.ohP, wd.o2P, wd.om2P]

/-- The descriptor as 43 cells. -/
lemma desc_eq (wdP : ℕ) :
    Assn.list wdP wd.desc =
      (wdP ↦ wd.s1) * (wdP + 1 ↦ wd.k) * (wdP + 2 ↦ wd.r) * (wdP + 3 ↦ wd.T) * (wdP + 4 ↦ wd.sI) *
      (wdP + 5 ↦ wd.sQ) * (wdP + 6 ↦ wd.bsz) * (wdP + 7 ↦ wd.tk) * (wdP + 8 ↦ wd.lim) *
      (wdP + 9 ↦ wd.frP) * (wdP + 10 ↦ wd.aP) * (wdP + 11 ↦ wd.bdAP) * (wdP + 12 ↦ wd.dP) *
      (wdP + 13 ↦ wd.xsP) * (wdP + 14 ↦ wd.zP) * (wdP + 15 ↦ wd.emAP) * (wdP + 16 ↦ wd.iP) *
      (wdP + 17 ↦ wd.emP) * (wdP + 18 ↦ wd.vOutP) * (wdP + 19 ↦ wd.bdOutP) *
      (wdP + 20 ↦ wd.hdrP) * (wdP + 21 ↦ wd.cP) * (wdP + 22 ↦ wd.cntP) * (wdP + 23 ↦ wd.mP) *
      (wdP + 24 ↦ wd.qP) * (wdP + 25 ↦ wd.outP) * (wdP + 26 ↦ wd.posP) * (wdP + 27 ↦ wd.bestP) *
      (wdP + 28 ↦ wd.resP) * (wdP + 29 ↦ wd.enP) * (wdP + 30 ↦ wd.offP) * (wdP + 31 ↦ wd.fP) *
      (wdP + 32 ↦ wd.tP) * (wdP + 33 ↦ wd.stP) * (wdP + 34 ↦ wd.hP) * (wdP + 35 ↦ wd.nodeOutP) *
      (wdP + 36 ↦ wd.gbP) * (wdP + 37 ↦ wd.tcP) * (wdP + 38 ↦ wd.mo1P) * (wdP + 39 ↦ wd.mo2P) *
      (wdP + 40 ↦ wd.ohP) * (wdP + 41 ↦ wd.o2P) * (wdP + 42 ↦ wd.om2P) := by
  simp only [desc, Assn.list, mul_one, mul_assoc, Nat.add_assoc]

/-- The two vertex/boundary output buffers shared by Lemma 10.1 and both splits. -/
@[expose, irreducible] def sharedBufs : Assn :=
  ⨆ (wvOut : List ℕ) (wbdOut : List ℕ),
    ⌜wvOut.length = wd.nvS ∧ wbdOut.length = wd.nvS⌝ *
    Assn.list wd.vOutP wvOut * Assn.list wd.bdOutP wbdOut

lemma sharedBufs_eq :
    wd.sharedBufs =
      ⨆ (wvOut : List ℕ) (wbdOut : List ℕ),
        ⌜wvOut.length = wd.nvS ∧ wbdOut.length = wd.nvS⌝ *
        Assn.list wd.vOutP wvOut * Assn.list wd.bdOutP wbdOut := by
  unfold sharedBufs; rfl

lemma le_sharedBufs {wvOut wbdOut : List ℕ}
    (h : wvOut.length = wd.nvS ∧ wbdOut.length = wd.nvS) :
    Assn.list wd.vOutP wvOut * Assn.list wd.bdOutP wbdOut ≤ wd.sharedBufs := by
  rw [sharedBufs_eq]
  exact Assn.le_iSup_of wvOut (Assn.le_iSup_of wbdOut (by simpa only [mul_assoc] using Assn.le_pure_mul h le_rfl))

/-- The scratch buffers touched only by the splits (`sbdSplit` and `sbdSplitPartitionImplicit`). -/
@[expose, irreducible] def splitCommonBufs : Assn :=
  ⨆ (wgb : List ℕ) (wtc : List ℕ) (wmo1 : List ℕ)
    (wc0 : ℕ) (wc1 : ℕ) (wd0 : ℕ) (wd1 : ℕ) (wg0 : ℕ) (wg1 : ℕ),
    ⌜wgb.length = wd.nvS ∧ wtc.length = 2 * wd.nvS ∧ wmo1.length = wd.AM⌝ *
    Assn.list wd.gbP wgb * Assn.list wd.tcP wtc * Assn.list wd.mo1P wmo1 *
    (wd.ohP ↦ wc0) * ((wd.ohP + 1) ↦ wc1) * (wd.o2P ↦ wd0) * ((wd.o2P + 1) ↦ wd1) *
    (wd.om2P ↦ wg0) * ((wd.om2P + 1) ↦ wg1)

lemma splitCommonBufs_eq :
    wd.splitCommonBufs =
      ⨆ (wgb : List ℕ) (wtc : List ℕ) (wmo1 : List ℕ)
        (wc0 : ℕ) (wc1 : ℕ) (wd0 : ℕ) (wd1 : ℕ) (wg0 : ℕ) (wg1 : ℕ),
        ⌜wgb.length = wd.nvS ∧ wtc.length = 2 * wd.nvS ∧ wmo1.length = wd.AM⌝ *
        Assn.list wd.gbP wgb * Assn.list wd.tcP wtc * Assn.list wd.mo1P wmo1 *
        (wd.ohP ↦ wc0) * ((wd.ohP + 1) ↦ wc1) * (wd.o2P ↦ wd0) * ((wd.o2P + 1) ↦ wd1) *
        (wd.om2P ↦ wg0) * ((wd.om2P + 1) ↦ wg1) := by
  unfold splitCommonBufs; rfl

lemma le_splitCommonBufs {wgb wtc wmo1 : List ℕ} {wc0 wc1 wd0 wd1 wg0 wg1 : ℕ}
    (h : wgb.length = wd.nvS ∧ wtc.length = 2 * wd.nvS ∧ wmo1.length = wd.AM) :
    Assn.list wd.gbP wgb * Assn.list wd.tcP wtc * Assn.list wd.mo1P wmo1 *
    (wd.ohP ↦ wc0) * ((wd.ohP + 1) ↦ wc1) * (wd.o2P ↦ wd0) * ((wd.o2P + 1) ↦ wd1) *
    (wd.om2P ↦ wg0) * ((wd.om2P + 1) ↦ wg1) ≤ wd.splitCommonBufs := by
  rw [splitCommonBufs_eq]
  exact Assn.le_iSup_of wgb (Assn.le_iSup_of wtc (Assn.le_iSup_of wmo1 (Assn.le_iSup_of wc0
    (Assn.le_iSup_of wc1 (Assn.le_iSup_of wd0 (Assn.le_iSup_of wd1 (Assn.le_iSup_of wg0
    (Assn.le_iSup_of wg1 (by simpa only [mul_assoc] using Assn.le_pure_mul h le_rfl)))))))))

/-- The two scratch buffers touched only by the partition split (`sbdSplitPartitionImplicit`). -/
@[expose, irreducible] def partOnlyBufs : Assn :=
  ⨆ (wnodeOut : List ℕ) (wmo2 : List ℕ),
    ⌜wnodeOut.length = wd.L ∧ wmo2.length = wd.AM⌝ *
    Assn.list wd.nodeOutP wnodeOut * Assn.list wd.mo2P wmo2

lemma partOnlyBufs_eq :
    wd.partOnlyBufs =
      ⨆ (wnodeOut : List ℕ) (wmo2 : List ℕ),
        ⌜wnodeOut.length = wd.L ∧ wmo2.length = wd.AM⌝ *
        Assn.list wd.nodeOutP wnodeOut * Assn.list wd.mo2P wmo2 := by
  unfold partOnlyBufs; rfl

lemma le_partOnlyBufs {wnodeOut wmo2 : List ℕ}
    (h : wnodeOut.length = wd.L ∧ wmo2.length = wd.AM) :
    Assn.list wd.nodeOutP wnodeOut * Assn.list wd.mo2P wmo2 ≤ wd.partOnlyBufs := by
  rw [partOnlyBufs_eq]
  exact Assn.le_iSup_of wnodeOut (Assn.le_iSup_of wmo2 (by simpa only [mul_assoc] using Assn.le_pure_mul h le_rfl))

/-- The scratch buffers touched only by Lemma 10.1 (`kpLemma101`). -/
@[expose, irreducible] def kpOnlyBufs (E : ℕ) : Assn :=
  ⨆ (wbdA : List ℕ) (wdbuf : List ℕ) (wxbuf : List ℕ) (wzbuf : List ℕ) (wibuf : List ℕ)
    (wcb : List ℕ) (wqb : List ℕ) (wout : List ℕ) (wbest : List ℕ) (wen : List ℕ)
    (wF : List ℕ) (wTw : List ℕ) (wstk : List ℕ)
    (wh0 : ℕ) (wh1 : ℕ) (wz0 : ℕ) (wb0 : ℕ) (wb1 : ℕ)
    (ws0 : ℕ) (ws1 : ℕ) (ws2 : ℕ) (ws3 : ℕ),
    ⌜wbdA.length = wd.nrS ∧ wdbuf.length = wd.nrS ∧ wxbuf.length = wd.nrS ∧
      wzbuf.length = wd.nrS ∧ wibuf.length = wd.niS ∧ wcb.length = wd.T + 1 ∧
      wqb.length = wd.T + 1 ∧ wout.length = wd.noS ∧ wbest.length = wd.T ∧
      wen.length = wd.L ∧ wF.length = wd.T ∧ wTw.length = wd.T ∧ wstk.length = wd.T⌝ *
    Assn.list wd.bdAP wbdA * Assn.list wd.dP wdbuf * Assn.list wd.xsP wxbuf *
    Assn.list wd.zP wzbuf * Assn.list wd.emAP (List.replicate E 0) * Assn.list wd.iP wibuf *
    Assn.list wd.emP (List.replicate E 0) * (wd.hdrP ↦ wh0) * ((wd.hdrP + 1) ↦ wh1) *
    Assn.list wd.cP wcb * Assn.list wd.cntP (List.replicate (wd.s1 + 1) 0) *
    Assn.list wd.qP wqb * Assn.list wd.outP wout * (wd.posP ↦ wz0) *
    Assn.list wd.bestP wbest * (wd.resP ↦ wb0) * ((wd.resP + 1) ↦ wb1) *
    Assn.list wd.enP wen * Assn.list wd.fP wF * Assn.list wd.tP wTw *
    Assn.list wd.stP wstk * (wd.hP ↦ ws0) * ((wd.hP + 1) ↦ ws1) *
    ((wd.hP + 2) ↦ ws2) * ((wd.hP + 3) ↦ ws3)

lemma kpOnlyBufs_eq (E : ℕ) :
    wd.kpOnlyBufs E =
      ⨆ (wbdA : List ℕ) (wdbuf : List ℕ) (wxbuf : List ℕ) (wzbuf : List ℕ) (wibuf : List ℕ)
        (wcb : List ℕ) (wqb : List ℕ) (wout : List ℕ) (wbest : List ℕ) (wen : List ℕ)
        (wF : List ℕ) (wTw : List ℕ) (wstk : List ℕ)
        (wh0 : ℕ) (wh1 : ℕ) (wz0 : ℕ) (wb0 : ℕ) (wb1 : ℕ)
        (ws0 : ℕ) (ws1 : ℕ) (ws2 : ℕ) (ws3 : ℕ),
        ⌜wbdA.length = wd.nrS ∧ wdbuf.length = wd.nrS ∧ wxbuf.length = wd.nrS ∧
          wzbuf.length = wd.nrS ∧ wibuf.length = wd.niS ∧ wcb.length = wd.T + 1 ∧
          wqb.length = wd.T + 1 ∧ wout.length = wd.noS ∧ wbest.length = wd.T ∧
          wen.length = wd.L ∧ wF.length = wd.T ∧ wTw.length = wd.T ∧ wstk.length = wd.T⌝ *
        Assn.list wd.bdAP wbdA * Assn.list wd.dP wdbuf * Assn.list wd.xsP wxbuf *
        Assn.list wd.zP wzbuf * Assn.list wd.emAP (List.replicate E 0) * Assn.list wd.iP wibuf *
        Assn.list wd.emP (List.replicate E 0) * (wd.hdrP ↦ wh0) * ((wd.hdrP + 1) ↦ wh1) *
        Assn.list wd.cP wcb * Assn.list wd.cntP (List.replicate (wd.s1 + 1) 0) *
        Assn.list wd.qP wqb * Assn.list wd.outP wout * (wd.posP ↦ wz0) *
        Assn.list wd.bestP wbest * (wd.resP ↦ wb0) * ((wd.resP + 1) ↦ wb1) *
        Assn.list wd.enP wen * Assn.list wd.fP wF * Assn.list wd.tP wTw *
        Assn.list wd.stP wstk * (wd.hP ↦ ws0) * ((wd.hP + 1) ↦ ws1) *
        ((wd.hP + 2) ↦ ws2) * ((wd.hP + 3) ↦ ws3) := by
  unfold kpOnlyBufs; rfl

lemma le_kpOnlyBufs {E : ℕ}
    {wbdA wdbuf wxbuf wzbuf wibuf wcb wqb wout wbest wen wF wTw wstk : List ℕ}
    {wh0 wh1 wz0 wb0 wb1 ws0 ws1 ws2 ws3 : ℕ}
    (h : wbdA.length = wd.nrS ∧ wdbuf.length = wd.nrS ∧ wxbuf.length = wd.nrS ∧
      wzbuf.length = wd.nrS ∧ wibuf.length = wd.niS ∧ wcb.length = wd.T + 1 ∧
      wqb.length = wd.T + 1 ∧ wout.length = wd.noS ∧ wbest.length = wd.T ∧
      wen.length = wd.L ∧ wF.length = wd.T ∧ wTw.length = wd.T ∧ wstk.length = wd.T) :
    Assn.list wd.bdAP wbdA * Assn.list wd.dP wdbuf * Assn.list wd.xsP wxbuf *
    Assn.list wd.zP wzbuf * Assn.list wd.emAP (List.replicate E 0) * Assn.list wd.iP wibuf *
    Assn.list wd.emP (List.replicate E 0) * (wd.hdrP ↦ wh0) * ((wd.hdrP + 1) ↦ wh1) *
    Assn.list wd.cP wcb * Assn.list wd.cntP (List.replicate (wd.s1 + 1) 0) *
    Assn.list wd.qP wqb * Assn.list wd.outP wout * (wd.posP ↦ wz0) *
    Assn.list wd.bestP wbest * (wd.resP ↦ wb0) * ((wd.resP + 1) ↦ wb1) *
    Assn.list wd.enP wen * Assn.list wd.fP wF * Assn.list wd.tP wTw *
    Assn.list wd.stP wstk * (wd.hP ↦ ws0) * ((wd.hP + 1) ↦ ws1) *
    ((wd.hP + 2) ↦ ws2) * ((wd.hP + 3) ↦ ws3) ≤ wd.kpOnlyBufs E := by
  rw [kpOnlyBufs_eq]
  exact Assn.le_iSup_of wbdA (Assn.le_iSup_of wdbuf (Assn.le_iSup_of wxbuf (Assn.le_iSup_of wzbuf
    (Assn.le_iSup_of wibuf (Assn.le_iSup_of wcb (Assn.le_iSup_of wqb (Assn.le_iSup_of wout
    (Assn.le_iSup_of wbest (Assn.le_iSup_of wen (Assn.le_iSup_of wF (Assn.le_iSup_of wTw
    (Assn.le_iSup_of wstk (Assn.le_iSup_of wh0 (Assn.le_iSup_of wh1 (Assn.le_iSup_of wz0
    (Assn.le_iSup_of wb0 (Assn.le_iSup_of wb1 (Assn.le_iSup_of ws0 (Assn.le_iSup_of ws1
    (Assn.le_iSup_of ws2 (Assn.le_iSup_of ws3
      (by simpa only [mul_assoc] using Assn.le_pure_mul h le_rfl))))))))))))))))))))))

/-- The arrays, with the contents `a0`, `la`, `lm`, `o0`, `o1` and `lf` of the arrays of `A`,
of the violator and of the ends named. -/
@[expose, irreducible] def areasK (E a0 : ℕ) (la lm : List ℕ) (o0 o1 : ℕ) (lf : List ℕ) : Assn :=
  (wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * Assn.list wd.mP lm *
  (wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) * Assn.list (wd.offP + 2) lf *
  wd.sharedBufs * wd.kpOnlyBufs E * wd.splitCommonBufs * wd.partOnlyBufs

/-- The arrays, with their sizes. -/
@[expose, irreducible] def areas (E : ℕ) : Assn :=
  ⨆ (a0 : ℕ) (la : List ℕ) (lm : List ℕ) (o0 : ℕ) (o1 : ℕ) (lf : List ℕ),
    ⌜la.length = wd.L * wd.T + wd.T ∧ lm.length = 4 ∧ lf.length = wd.L * wd.T⌝ *
    wd.areasK E a0 la lm o0 o1 lf

lemma areas_eq (E : ℕ) : wd.areas E =
    ⨆ (a0 : ℕ) (la : List ℕ) (lm : List ℕ) (o0 : ℕ) (o1 : ℕ) (lf : List ℕ),
      ⌜la.length = wd.L * wd.T + wd.T ∧ lm.length = 4 ∧ lf.length = wd.L * wd.T⌝ *
      wd.areasK E a0 la lm o0 o1 lf := by
  unfold areas; rfl

lemma areasK_parts (E a0 : ℕ) (la lm : List ℕ) (o0 o1 : ℕ) (lf : List ℕ) :
    wd.areasK E a0 la lm o0 o1 lf =
      (wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * Assn.list wd.mP lm *
      (wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) * Assn.list (wd.offP + 2) lf *
      wd.sharedBufs * wd.kpOnlyBufs E * wd.splitCommonBufs * wd.partOnlyBufs := by
  unfold areasK; rfl

/-- Close the arrays, from their contents and their sizes. -/
lemma le_areasK {E a0 : ℕ} {la lm : List ℕ} {o0 o1 : ℕ} {lf : List ℕ}
    {wbdA : List ℕ} {wdbuf : List ℕ} {wxbuf : List ℕ} {wzbuf : List ℕ} {wibuf : List ℕ}
    {wvOut : List ℕ} {wbdOut : List ℕ} {wcb : List ℕ} {wqb : List ℕ} {wout : List ℕ}
    {wbest : List ℕ} {wen : List ℕ} {wF : List ℕ} {wTw : List ℕ} {wstk : List ℕ}
    {wnodeOut : List ℕ} {wgb : List ℕ} {wtc : List ℕ} {wmo1 : List ℕ} {wmo2 : List ℕ} {wh0 : ℕ}
    {wh1 : ℕ} {wz0 : ℕ} {wb0 : ℕ} {wb1 : ℕ} {ws0 : ℕ} {ws1 : ℕ} {ws2 : ℕ} {ws3 : ℕ} {wc0 : ℕ}
    {wc1 : ℕ} {wd0 : ℕ} {wd1 : ℕ} {wg0 : ℕ} {wg1 : ℕ}
    (h : wbdA.length = wd.nrS ∧ wdbuf.length = wd.nrS ∧ wxbuf.length = wd.nrS ∧
      wzbuf.length = wd.nrS ∧ wibuf.length = wd.niS ∧ wvOut.length = wd.nvS ∧
      wbdOut.length = wd.nvS ∧ wcb.length = wd.T + 1 ∧ wqb.length = wd.T + 1 ∧
      wout.length = wd.noS ∧ wbest.length = wd.T ∧ wen.length = wd.L ∧ wF.length = wd.T ∧
      wTw.length = wd.T ∧ wstk.length = wd.T ∧ wnodeOut.length = wd.L ∧ wgb.length = wd.nvS ∧
      wtc.length = 2 * wd.nvS ∧ wmo1.length = wd.AM ∧ wmo2.length = wd.AM) :
    (wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * Assn.list wd.bdAP wbdA * Assn.list wd.dP wdbuf *
    Assn.list wd.xsP wxbuf * Assn.list wd.zP wzbuf * Assn.list wd.emAP (List.replicate E 0) *
    Assn.list wd.iP wibuf * Assn.list wd.emP (List.replicate E 0) * Assn.list wd.vOutP wvOut *
    Assn.list wd.bdOutP wbdOut * (wd.hdrP ↦ wh0) * ((wd.hdrP + 1) ↦ wh1) * Assn.list wd.cP wcb *
    Assn.list wd.cntP (List.replicate (wd.s1 + 1) 0) * Assn.list wd.mP lm * Assn.list wd.qP wqb *
    Assn.list wd.outP wout * (wd.posP ↦ wz0) * Assn.list wd.bestP wbest * (wd.resP ↦ wb0) *
    ((wd.resP + 1) ↦ wb1) * Assn.list wd.enP wen * (wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) *
    Assn.list (wd.offP + 2) lf * Assn.list wd.fP wF * Assn.list wd.tP wTw *
    Assn.list wd.stP wstk * (wd.hP ↦ ws0) * ((wd.hP + 1) ↦ ws1) * ((wd.hP + 2) ↦ ws2) *
    ((wd.hP + 3) ↦ ws3) * Assn.list wd.nodeOutP wnodeOut * Assn.list wd.gbP wgb *
    Assn.list wd.tcP wtc * Assn.list wd.mo1P wmo1 * Assn.list wd.mo2P wmo2 * (wd.ohP ↦ wc0) *
    ((wd.ohP + 1) ↦ wc1) * (wd.o2P ↦ wd0) * ((wd.o2P + 1) ↦ wd1) * (wd.om2P ↦ wg0) *
    ((wd.om2P + 1) ↦ wg1) ≤
      wd.areasK E a0 la lm o0 o1 lf := by
  rcases h with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20⟩
  have hperm : ∀ (A K1 Sh K2 M K3 Off K4 N1 SC1 N2 SC2 : Assn),
      A * K1 * Sh * K2 * M * K3 * Off * K4 * N1 * SC1 * N2 * SC2 =
        (A * M * Off) * Sh * (K1 * K2 * K3 * K4) * (SC1 * SC2) * (N1 * N2) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _; ac_rfl
  rw [areasK_parts]
  have heq := hperm
    ((wd.aP ↦ a0) * Assn.list (wd.aP + 1) la)
    (Assn.list wd.bdAP wbdA * Assn.list wd.dP wdbuf * Assn.list wd.xsP wxbuf *
      Assn.list wd.zP wzbuf * Assn.list wd.emAP (List.replicate E 0) * Assn.list wd.iP wibuf *
      Assn.list wd.emP (List.replicate E 0))
    (Assn.list wd.vOutP wvOut * Assn.list wd.bdOutP wbdOut)
    ((wd.hdrP ↦ wh0) * ((wd.hdrP + 1) ↦ wh1) * Assn.list wd.cP wcb *
      Assn.list wd.cntP (List.replicate (wd.s1 + 1) 0))
    (Assn.list wd.mP lm)
    (Assn.list wd.qP wqb * Assn.list wd.outP wout * (wd.posP ↦ wz0) * Assn.list wd.bestP wbest *
      (wd.resP ↦ wb0) * ((wd.resP + 1) ↦ wb1) * Assn.list wd.enP wen)
    ((wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) * Assn.list (wd.offP + 2) lf)
    (Assn.list wd.fP wF * Assn.list wd.tP wTw * Assn.list wd.stP wstk *
      (wd.hP ↦ ws0) * ((wd.hP + 1) ↦ ws1) * ((wd.hP + 2) ↦ ws2) * ((wd.hP + 3) ↦ ws3))
    (Assn.list wd.nodeOutP wnodeOut)
    (Assn.list wd.gbP wgb * Assn.list wd.tcP wtc * Assn.list wd.mo1P wmo1)
    (Assn.list wd.mo2P wmo2)
    ((wd.ohP ↦ wc0) * ((wd.ohP + 1) ↦ wc1) * (wd.o2P ↦ wd0) * ((wd.o2P + 1) ↦ wd1) *
      (wd.om2P ↦ wg0) * ((wd.om2P + 1) ↦ wg1))
  have hSh := wd.le_sharedBufs ⟨l6, l7⟩
  have hKp := wd.le_kpOnlyBufs (E := E) (wh0 := wh0) (wh1 := wh1) (wz0 := wz0) (wb0 := wb0)
    (wb1 := wb1) (ws0 := ws0) (ws1 := ws1) (ws2 := ws2) (ws3 := ws3)
    ⟨l1, l2, l3, l4, l5, l8, l9, l10, l11, l12, l13, l14, l15⟩
  have hSC := wd.le_splitCommonBufs (wc0 := wc0) (wc1 := wc1) (wd0 := wd0) (wd1 := wd1)
    (wg0 := wg0) (wg1 := wg1) ⟨l17, l18, l19⟩
  have hPt := wd.le_partOnlyBufs ⟨l16, l20⟩
  have hR := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (le_refl ((wd.aP ↦ a0) * Assn.list (wd.aP + 1) la * Assn.list wd.mP lm *
      ((wd.offP ↦ o0) * ((wd.offP + 1) ↦ o1) * Assn.list (wd.offP + 2) lf))) hSh) hKp) hSC) hPt
  simp only [mul_assoc] at heq hR ⊢
  rw [heq]; exact hR

/-- Close the arrays, from the sizes of the named lists. -/
lemma le_areas {E a0 : ℕ} {la lm : List ℕ} {o0 o1 : ℕ} {lf : List ℕ}
    (h : la.length = wd.L * wd.T + wd.T ∧ lm.length = 4 ∧ lf.length = wd.L * wd.T) :
    wd.areasK E a0 la lm o0 o1 lf ≤ wd.areas E := by
  rw [areas_eq]
  exact Assn.le_iSup_of a0 (Assn.le_iSup_of la (Assn.le_iSup_of lm (Assn.le_iSup_of o0
    (Assn.le_iSup_of o1 (Assn.le_iSup_of lf (Assn.le_pure_mul h le_rfl))))))

/-- The facts about the work areas: the parameters, and the areas below `2 ^ w`. -/
structure Ok (w k s wdP E : ℕ) : Prop where
  k_eq : wd.k = k
  s1_eq : wd.s1 = upBound s k
  r_eq : wd.r = 2 * k
  T_eq : wd.T = 3 * wd.s1 ^ wd.r
  sI_eq : wd.sI = wd.r * wd.T
  sQ_eq : wd.sQ = wd.r * wd.r * wd.T
  bsz_eq : wd.bsz = 2 * 2 ^ (2 * k) * pwBlk wd.sI wd.sQ
  tk_eq : wd.tk = 2 ^ (2 * k) * wd.bsz
  lim_eq : wd.lim = 2 ^ (2 * k) + 2
  big : 2 * wd.big + 30 < 2 ^ w
  wdW : wdP + 43 < 2 ^ w
  frW : wd.frP + 1 < 2 ^ w
  aPW : wd.aP + (1 + wd.L * wd.T + wd.T) < 2 ^ w
  bdAPW : wd.bdAP + wd.nrS < 2 ^ w
  dPW : wd.dP + wd.nrS < 2 ^ w
  xsPW : wd.xsP + wd.nrS < 2 ^ w
  zPW : wd.zP + wd.nrS < 2 ^ w
  emAPW : wd.emAP + E < 2 ^ w
  iPW : wd.iP + wd.niS < 2 ^ w
  emPW : wd.emP + E < 2 ^ w
  vOutPW : wd.vOutP + wd.nvS < 2 ^ w
  bdOutPW : wd.bdOutP + wd.nvS < 2 ^ w
  hdrPW : wd.hdrP + 2 < 2 ^ w
  cPW : wd.cP + (wd.T + 1) < 2 ^ w
  cntPW : wd.cntP + (wd.s1 + 1) < 2 ^ w
  mPW : wd.mP + 4 < 2 ^ w
  qPW : wd.qP + (wd.T + 1) < 2 ^ w
  outPW : wd.outP + wd.noS < 2 ^ w
  posPW : wd.posP + 1 < 2 ^ w
  bestPW : wd.bestP + wd.T < 2 ^ w
  resPW : wd.resP + 2 < 2 ^ w
  enPW : wd.enP + wd.L < 2 ^ w
  offPW : wd.offP + (2 + wd.L * wd.T) < 2 ^ w
  fPW : wd.fP + wd.T < 2 ^ w
  tPW : wd.tP + wd.T < 2 ^ w
  stPW : wd.stP + wd.T < 2 ^ w
  hPW : wd.hP + 4 < 2 ^ w
  nodeOutPW : wd.nodeOutP + wd.L < 2 ^ w
  gbPW : wd.gbP + wd.nvS < 2 ^ w
  tcPW : wd.tcP + 2 * wd.nvS < 2 ^ w
  mo1PW : wd.mo1P + wd.AM < 2 ^ w
  mo2PW : wd.mo2P + wd.AM < 2 ^ w
  ohPW : wd.ohP + 2 < 2 ^ w
  o2PW : wd.o2P + 2 < 2 ^ w
  om2PW : wd.om2P + 2 < 2 ^ w

end UpWd

/-- Cut `n ≤ a` words from the front of a tank of `R ≥ a` words, and drop the next `a - n`. -/
lemma tank_cut {h n a R : ℕ} (hn : n ≤ a) (ha : a ≤ R) :
    Assn.tank h R ≤ Assn.tank h n * Assn.tank (h + a) (R - a) * Assn.gc := by
  have e1 : R = n + ((a - n) + (R - a)) := by wr_omega
  rw [e1, DownWL.tank_add, DownWL.tank_add, show h + n + (a - n) = h + a by wr_omega,
    show n + (a - n + (R - a)) - a = R - a by wr_omega]
  calc Assn.tank h n * (Assn.tank (h + n) (a - n) * Assn.tank (h + a) (R - a))
      = Assn.tank h n * Assn.tank (h + a) (R - a) * Assn.tank (h + n) (a - n) := by
        simp only [mul_assoc, mul_comm (Assn.tank (h + n) (a - n))]
    _ ≤ _ := Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_tank _ _)

/-- The cost of Lemma 10.1 grows with the order `β` of `A`. -/
lemma kpLemma101Cost_mono {a β β' s k r p bl : ℕ} (hb : β ≤ β') :
    kpLemma101Cost a β s k r p bl ≤ kpLemma101Cost a β' s k r p bl := by
  unfold kpLemma101Cost kpLoopCost kpRefineCost
  have h2 : 2 ^ β ≤ 2 ^ β' := Nat.pow_le_pow_right (by norm_num) hb
  have hI : kpIterCost (a + 2 ^ β * (p * s ^ r)) β s k r p bl ≤
      kpIterCost (a + 2 ^ β' * (p * s ^ r)) β' s k r p bl := by
    unfold kpIterCost
    have := kwMainBound_mono (s := s) (k := k) (r := r) (p := p)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (p * s ^ r) h2) a) hb
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ this) _) _) _
  have hR : kpRefTurn β r (p * s ^ r) ≤ kpRefTurn β' r (p * s ^ r) := by
    unfold kpRefTurn
    exact Nat.add_le_add_right (kpRefOneCost_mono hb le_rfl) _
  have e1 := Nat.mul_le_mul h2 hI
  have e2 := Nat.mul_le_mul h2 (Nat.add_le_add_right hR 10)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right e1 _)
    (Nat.add_le_add_right e2 _)) _

end MinorDecomp
