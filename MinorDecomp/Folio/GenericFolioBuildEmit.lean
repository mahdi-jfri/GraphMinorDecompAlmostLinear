module

public import MinorDecomp.Folio.GenericFolioRunBuild
import MinorDecomp.Wram.FastArithHook

/-!
# Verification of `gfRunEmit` and `gfRunBuildEmit` for `[KPS, Lemma 8.1]`

This file verifies `gfRunEmit_meets` (Phase 3 row-model emission + header write) and the thin
2-call wrapper `gfRunBuildEmit_meets` connecting `gfRunBuild` and `gfRunEmit`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Specification of `gfRunEmit`. -/
def gfRunEmitSpec (w k δ : ℕ) :
    Spec (Σ' (G : Graph) (X : Finset ℕ), CliqueData G X k δ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun ⟨G, X, C, cVTailOut, cTTailOut, om1, rowTbl, work2⟩ args =>
    let K := k + δ
    let q := work2 + 4 * G.n + 4 * K + k + 2
    ⨆ (hdr : ℕ),
    ⌜args = [k, δ, G.n, rowTbl, (allCanonicalRowSpecs k δ).length, work2, hdr] ∧
      G.IsValid ∧ X.card = k ∧
      cVTailOut.length = G.n - start C.cV K ∧
      cTTailOut.length = G.n - start C.cT K ∧
      start C.cV K ≤ G.n ∧ start C.cT K ≤ G.n ∧
      om1.length = 2 ∧
      rowTbl + (rowTable k δ).length < 2 ^ w ∧
      work2 + gfPhase3Space k δ G.n + genericFolioOutCap k δ G.n < 2 ^ w ∧
      hdr + 2 < 2 ^ w ∧
      (allCanonicalRowSpecs k δ).length + 2 ^ (K * K) + 2 < 2 ^ w ∧
      K * K + 4 * K + 10 < 2 ^ w⌝ *
      Assn.list rowTbl (rowTable k δ) *
      Assn.block work2 (4 * G.n + 4 * K + k + 2) *
      Assn.list q (offsets K C.cV) *
      Assn.list (q + (K + 1)) (targets K C.cV ++ cVTailOut) *
      Assn.list (q + (K + 1) + G.n) (offsets K C.cT) *
      Assn.list (q + (K + 1) + G.n + (K + 1)) (targets K C.cT ++ cTTailOut) *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n) C.joinMat *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K) (List.replicate K 0) *
      Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K + K) om1 *
      Assn.free (work2 + gfPhase3Space k δ G.n) (genericFolioOutCap k δ G.n) *
      Assn.free hdr 2
  post := fun ⟨G, X, _, _, _, _, rowTbl, work2⟩ args v =>
    let outCap := genericFolioOutCap k δ G.n
    let outPtr := work2 + gfPhase3Space k δ G.n
    ⨆ (hdr : ℕ) (out : List ℕ),
    ⌜args = [k, δ, G.n, rowTbl, (allCanonicalRowSpecs k δ).length, work2, hdr] ∧
      v = outPtr + outCap ∧ out.length ≤ outCap ∧
      IsGenericFolioOutput G X δ out⌝ *
      Assn.list rowTbl (rowTable k δ) *
      Assn.block work2 (gfPhase3Space k δ G.n) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (outCap - out.length) *
      (hdr ↦ outPtr) * (hdr + 1 ↦ out.length)

/-- Step cost of `gfRunEmit`. -/
def gfRunEmitCost (k δ n : ℕ) : ℕ :=
  gfEmitAllRowsCost k δ n + 160

private lemma runEmit_repack_suffix (k δ n p2 : ℕ)
    {cVOffL cVBufL cTOffL cTBufL jmL headL omL : List ℕ}
    (h10 : cVOffL.length = k + δ + 1) (h11 : cVBufL.length = n)
    (h12 : cTOffL.length = k + δ + 1) (h13 : cTBufL.length = n) (h14 : jmL.length = (k + δ) * (k + δ))
    (h15 : headL.length = k + δ) (h16 : omL.length = 2) :
    let K := k + δ
    let q := p2 + 4 * n + 4 * K + k + 2
    Assn.block p2 (4 * n + 4 * K + k + 2) *
      Assn.list q cVOffL * Assn.list (q + (K + 1)) cVBufL *
      Assn.list (q + (K + 1) + n) cTOffL * Assn.list (q + (K + 1) + n + (K + 1)) cTBufL *
      Assn.list (q + (K + 1) + n + (K + 1) + n) jmL *
      Assn.list (q + (K + 1) + n + (K + 1) + n + K * K) headL *
      Assn.list (q + (K + 1) + n + (K + 1) + n + K * K + K) omL ≤
    Assn.block p2 (gfPhase3Space k δ n) := by
  dsimp only; wr_set K := k + δ; wr_set q := p2 + 4 * n + 4 * K + k + 2
  have hb10 := Assn.list_le_block (a := q) h10
  have hb11 := Assn.list_le_block (a := q + (K + 1)) h11
  have hb12 := Assn.list_le_block (a := q + (K + 1) + n) h12
  have hb13 := Assn.list_le_block (a := q + (K + 1) + n + (K + 1)) h13
  have hb14 := Assn.list_le_block (a := q + (K + 1) + n + (K + 1) + n) h14
  have hb15 := Assn.list_le_block (a := q + (K + 1) + n + (K + 1) + n + K * K) h15
  have hb16 := Assn.list_le_block (a := q + (K + 1) + n + (K + 1) + n + K * K + K) h16
  calc _ ≤ Assn.block p2 (4 * n + 4 * K + k + 2) *
        Assn.block q (K + 1) * Assn.block (q + (K + 1)) n *
        Assn.block (q + (K + 1) + n) (K + 1) * Assn.block (q + (K + 1) + n + (K + 1)) n *
        Assn.block (q + (K + 1) + n + (K + 1) + n) (K * K) *
        Assn.block (q + (K + 1) + n + (K + 1) + n + K * K) K *
        Assn.block (q + (K + 1) + n + (K + 1) + n + K * K + K) 2 := by gcongr
    _ = Assn.block p2 (gfPhase3Space k δ n) := by
        repeat rw [block_mul_block (by wr_omega)]
        unfold gfPhase3Space; congr 1; dsimp only [K]; wr_omega

private def gfEmitAllRowsSpecAbs (w k δ nr : ℕ) (outCapFn : ℕ → ℕ) (rt : List ℕ) :
    Spec (EmitAllInput k δ) where
  pre := fun ⟨G, _, C, inp⟩ args =>
    let K := k + δ
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ),
    ⌜args = [K, nr, tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta] ∧
      inp.head0.length = K ∧ inp.om0.length = 2 ∧
      outCapFn G.n ≤ inp.out0.length ∧
      rt.length < 2 ^ w ∧ inp.out0.length < 2 ^ w ∧
      G.n < 2 ^ w ∧ K * K < 2 ^ w ∧
      joinMatA + K * K < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list tblA rt *
      Assn.list cVOffA (offsets K C.cV) *
      Assn.list cVBufA (targets K C.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K C.cT) *
      Assn.list cTBufA (targets K C.cT ++ inp.cTTail) *
      Assn.list joinMatA C.joinMat *
      Assn.list headA inp.head0 *
      Assn.list outA inp.out0 *
      Assn.list outMeta inp.om0
  post := fun ⟨G, X, C, inp⟩ args outLen =>
    let K := k + δ
    ⨆ (tblA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ) (cTOffA : ℕ) (cTBufA : ℕ)
      (joinMatA : ℕ) (headA : ℕ) (outA : ℕ) (outMeta : ℕ)
      (head1 : List ℕ) (om1 : List ℕ) (out : List ℕ),
    ⌜args = [K, nr, tblA, cVOffA, cVBufA, cTOffA, cTBufA, joinMatA, headA, outA, outMeta] ∧
      outLen = out.length ∧ out.length ≤ outCapFn G.n ∧
      head1.length = K ∧ om1.length = 2 ∧
      (X.card = k → IsGenericFolioOutput G X δ out)⌝ *
      Assn.list tblA rt *
      Assn.list cVOffA (offsets K C.cV) *
      Assn.list cVBufA (targets K C.cV ++ inp.cVTail) *
      Assn.list cTOffA (offsets K C.cT) *
      Assn.list cTBufA (targets K C.cT ++ inp.cTTail) *
      Assn.list joinMatA C.joinMat *
      Assn.list headA head1 *
      Assn.list outA (out ++ inp.out0.drop out.length) *
      Assn.list outMeta om1

set_option maxHeartbeats 400000 in
private theorem gfRunEmit_meets_abs {w k δ nr : ℕ} {outCapFn costEmit : ℕ → ℕ} {rt : List ℕ}
    {p : Program} {f emitAllP : ℕ}
    (hp : p.procs[f]? = some (gfRunEmit emitAllP))
    (houtCap_fn : ∀ n, nr * (2 * n + 4 * (k + δ) + (k + δ) * (k + δ) + 10) + 1 = outCapFn n)
    (hemit : Meets w p emitAllP ((gfEmitAllRowsSpecAbs w k δ nr outCapFn rt).withCost fun x _ =>
      costEmit x.G.n)) :
    Meets w p f
      ({ pre := fun ⟨G, X, C, cVTailOut, cTTailOut, om1, rowTbl, work2⟩ args =>
          let K := k + δ
          let q := work2 + 4 * G.n + 4 * K + k + 2
          ⨆ (hdr : ℕ),
          ⌜args = [k, δ, G.n, rowTbl, nr, work2, hdr] ∧
            G.IsValid ∧ X.card = k ∧
            cVTailOut.length = G.n - start C.cV K ∧
            cTTailOut.length = G.n - start C.cT K ∧
            start C.cV K ≤ G.n ∧ start C.cT K ≤ G.n ∧
            om1.length = 2 ∧
            rowTbl + rt.length < 2 ^ w ∧
            work2 + gfPhase3Space k δ G.n + outCapFn G.n < 2 ^ w ∧
            hdr + 2 < 2 ^ w ∧
            nr + 2 ^ (K * K) + 2 < 2 ^ w ∧
            K * K + 4 * K + 10 < 2 ^ w⌝ *
            Assn.list rowTbl rt *
            Assn.block work2 (4 * G.n + 4 * K + k + 2) *
            Assn.list q (offsets K C.cV) *
            Assn.list (q + (K + 1)) (targets K C.cV ++ cVTailOut) *
            Assn.list (q + (K + 1) + G.n) (offsets K C.cT) *
            Assn.list (q + (K + 1) + G.n + (K + 1)) (targets K C.cT ++ cTTailOut) *
            Assn.list (q + (K + 1) + G.n + (K + 1) + G.n) C.joinMat *
            Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K) (List.replicate K 0) *
            Assn.list (q + (K + 1) + G.n + (K + 1) + G.n + K * K + K) om1 *
            Assn.free (work2 + gfPhase3Space k δ G.n) (outCapFn G.n) *
            Assn.free hdr 2
         post := fun ⟨G, X, _, _, _, _, rowTbl, work2⟩ args v =>
          let outCap := outCapFn G.n
          let outPtr := work2 + gfPhase3Space k δ G.n
          ⨆ (hdr : ℕ) (out : List ℕ),
          ⌜args = [k, δ, G.n, rowTbl, nr, work2, hdr] ∧
            v = outPtr + outCap ∧ out.length ≤ outCap ∧
            IsGenericFolioOutput G X δ out⌝ *
            Assn.list rowTbl rt *
            Assn.block work2 (gfPhase3Space k δ G.n) *
            Assn.list outPtr out *
            Assn.block (outPtr + out.length) (outCap - out.length) *
            (hdr ↦ outPtr) * (hdr + 1 ↦ out.length) :
          Spec (Σ' (G : Graph) (X : Finset ℕ), CliqueData G X k δ × List ℕ × List ℕ × List ℕ × ℕ × ℕ)
      }.withCost fun x _ => costEmit x.1.n + 160) := by
  sep_enter ⟨G, X, C, cVTailOut, cTTailOut, om1, rowTbl, work2⟩
    with hG hXcard hcVTail hcTTail hscV hscT hom1 hrowTbl_fit hwork2_fit hhdr_fit hnr_w hKK_w
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrowLen_w : rt.length < 2 ^ w := by wr_omega
  have hwork2_fit' : work2 + (6 * G.n + 7 * (k + δ) + k + (k + δ) * (k + δ) + 6) + outCapFn G.n < 2 ^ w := by
    unfold gfPhase3Space at hwork2_fit; dsimp only at hwork2_fit; exact hwork2_fit
  have houtCap_eq : nr * (2 * G.n + 4 * (k + δ) + (k + δ) * (k + δ) + 10) + 1 = outCapFn G.n :=
    houtCap_fn G.n
  have honeCap_w : 2 * G.n + 4 * (k + δ) + (k + δ) * (k + δ) + 10 < 2 ^ w := by wr_omega
  have houtCap_mul_w : nr * (2 * G.n + 4 * (k + δ) + (k + δ) * (k + δ) + 10) + 1 < 2 ^ w := by
    rw [houtCap_eq]; wr_omega
  generalize houtPtr_def : work2 + gfPhase3Space k δ G.n = outPtr0 at *
  generalize hPost : (fun (o : Outcome) (_ : Regs) =>
      ({ pre := _, post := fun ⟨G, X, _, _, _, _, rowTbl, work2⟩ args v =>
          let outCap := outCapFn G.n
          let outPtr := work2 + gfPhase3Space k δ G.n
          ⨆ (hdr : ℕ) (out : List ℕ),
          ⌜args = [k, δ, G.n, rowTbl, nr, work2, hdr] ∧
            v = outPtr + outCap ∧ out.length ≤ outCap ∧
            IsGenericFolioOutput G X δ out⌝ *
            Assn.list rowTbl rt *
            Assn.block work2 (gfPhase3Space k δ G.n) *
            Assn.list outPtr out *
            Assn.block (outPtr + out.length) (outCap - out.length) *
            (hdr ↦ outPtr) * (hdr + 1 ↦ out.length) :
          Spec (Σ' (G : Graph) (X : Finset ℕ), CliqueData G X k δ × List ℕ × List ℕ × List ℕ × ℕ × ℕ)
      }.withCost fun x _ => costEmit x.1.n + 160).post
        ⟨G, X, C, cVTailOut, cTTailOut, om1, rowTbl, work2⟩
        [k, δ, G.n, rowTbl, nr, work2, hdr] o.value) = postFn
  sep_step -- K := k + δ
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst cVOff cVBuf cTOff cTBuf joinMat headBuf om2
  have houtPtr_eq : work2 + 4 * G.n + 4 * (k + δ) + k + 2 + (k + δ + 1) + G.n +
      (k + δ + 1) + G.n + (k + δ) * (k + δ) + (k + δ) + 2 = outPtr0 := by
    rw [← houtPtr_def]; unfold gfPhase3Space; dsimp only; wr_omega
  sep_step -- outPtr := om2 + 2
  sep_step -- outCap := ...
  have hout0_free : Assn.free outPtr0 (outCapFn G.n) = Assn.list outPtr0 (List.replicate (outCapFn G.n) 0) := rfl
  sep_apply hout0_free
  have houtPtr_reg : outPtr = outPtr0 := by rw [houtPtr]; exact houtPtr_eq
  sep_apply (congrArg (fun a => Assn.list a (List.replicate (outCapFn G.n) 0)) houtPtr_reg.symm)
  have hout_cap_ge : outCapFn G.n ≤ (List.replicate (outCapFn G.n) 0).length := by simp
  have hout_cap_w : (List.replicate (outCapFn G.n) 0).length < 2 ^ w := by simp; wr_omega
  sep_step from (⟨G, X, C, ⟨cVTailOut, cTTailOut, List.replicate (k + δ) 0, List.replicate (outCapFn G.n) 0, om1⟩⟩ : EmitAllInput k δ)
  clear hemit
  have hhdr_free : Assn.free hdr 2 = Assn.list hdr [0, 0] := rfl
  sep_apply hhdr_free
  have houtPtr_w : outPtr < 2 ^ w := by rw [houtPtr_reg]; wr_omega
  have houtLen_w : out.length < 2 ^ w := by wr_omega
  sep_step -- mem[hdr] := outPtr
  sep_step -- mem[hdr + 1] := outLen
  have hv_eq : outPtr + outCap = outPtr0 + outCapFn G.n := by rw [houtPtr_reg, houtCap, houtCap_eq]
  have hv_w : outPtr + outCap < 2 ^ w := by rw [hv_eq]; wr_omega
  sep_step -- v := outPtr + outCap
  sep_apply (runEmit_repack_suffix k δ G.n work2
    (length_offsets (k + δ) C.cV)
    (by rw [List.length_append, length_targets]; wr_omega)
    (length_offsets (k + δ) C.cT)
    (by rw [List.length_append, length_targets]; wr_omega)
    C.joinMat_len
    (by assumption : head1.length = k + δ)
    (by assumption : om1_1.length = 2))
  have hout_split : Assn.list outPtr (out ++ (List.replicate (outCapFn G.n) 0).drop out.length) ≤
      Assn.list outPtr0 out * Assn.block (outPtr0 + out.length) (outCapFn G.n - out.length) := by
    rw [houtPtr_reg, Assn.list_append]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp))
  sep_apply hout_split
  have hhdr_eq : Assn.list hdr (([0, 0].set 0 outPtr).set 1 out.length) = (hdr ↦ outPtr0) * (hdr + 1 ↦ out.length) := by
    rw [houtPtr_reg]; simp [List.set, Assn.list_cons, Assn.list_nil]
  sep_apply hhdr_eq
  refine SE.ret (v := outPtr0 + outCapFn G.n) (hv_eq ▸ EvalsTo.reg 18) (by rfl : (((Expr.reg 18).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  rw [← hPost]
  dsimp only [Spec.withCost]
  simp only [houtPtr_def]
  have hout_valid : IsGenericFolioOutput G X δ out :=
    (by assumption : X.card = k → IsGenericFolioOutput G X δ out) hXcard
  sep_exists hdr, out

theorem gfRunEmit_meets {w k δ : ℕ} {p : Program} {f emitAllP : ℕ}
    (hp : p.procs[f]? = some (gfRunEmit emitAllP))
    (hemit : Meets w p emitAllP ((gfEmitAllRowsSpec w k δ).withCost fun x _ =>
      gfEmitAllRowsCost k δ x.G.n)) :
    Meets w p f ((gfRunEmitSpec w k δ).withCost fun x _ => gfRunEmitCost k δ x.1.n) :=
  gfRunEmit_meets_abs (nr := (allCanonicalRowSpecs k δ).length)
    (outCapFn := genericFolioOutCap k δ) (costEmit := gfEmitAllRowsCost k δ)
    (rt := rowTable k δ) hp (fun _ => rfl) hemit

/-- Specification of `gfRunBuildEmit`. -/
def gfRunBuildEmitSpec (w k δ : ℕ) :
    Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ × List ℕ × List Path × ℕ × ℕ × ℕ) where
  pre := fun (G, M, h, X, avail, S, ps, rowTbl, incG, work2) args =>
    let W := S.map (avail.getD · 0)
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ)
      (availA : ℕ) (wBuf : ℕ) (winFlow : ℕ) (resMeta : ℕ) (hdr : ℕ),
    ⌜args = [k, δ, gAddr, brOff, brVerts, clEdges, h, availA, wBuf, winFlow, resMeta, hdr] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ idx ∈ S, idx < avail.length) ∧ (∀ bi ∈ avail, bi < h) ∧ W.Nodup ∧
      (∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X.toFinset) ∧
      ps.length = k ∧ X.toFinset.card = k ∧ S.length = k + δ ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X.toFinset : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      (0 :: ps.length :: ps.flatMap Path.encode).length < 2 ^ w ∧
      rowTbl + (rowTable k δ).length < 2 ^ w ∧
      incG + G.n + 1 + (G.m + G.m) + (G.m + G.m) < 2 ^ w ∧
      work2 + gfPhase3Space k δ G.n + genericFolioOutCap k δ G.n < 2 ^ w ∧
      resMeta + 4 < 2 ^ w ∧
      hdr + 2 < 2 ^ w ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      M.edge.length < 2 ^ w ∧
      (allCanonicalRowSpecs k δ).length + 2 ^ ((k + δ) * (k + δ)) + 2 < 2 ^ w ∧
      (k + δ) * (k + δ) + 4 * (k + δ) + 10 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      minorModelAssn brOff brVerts clEdges h M *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list resMeta [rowTbl, (allCanonicalRowSpecs k δ).length, incG, work2] *
      Assn.list rowTbl (rowTable k δ) *
      Wram.incAssn incG (incG + G.n + 1) (incG + G.n + 1 + (G.m + G.m)) G *
      Assn.free work2 (gfPhase3Space k δ G.n) *
      Assn.free (work2 + gfPhase3Space k δ G.n) (genericFolioOutCap k δ G.n) *
      Assn.free hdr 2
  post := fun (G, M, h, X, avail, S, ps, rowTbl, incG, work2) args v =>
    let outCap := genericFolioOutCap k δ G.n
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ)
      (availA : ℕ) (wBuf : ℕ) (winFlow : ℕ) (resMeta : ℕ) (hdr : ℕ) (out : List ℕ),
    let outPtr := work2 + gfPhase3Space k δ G.n
    ⌜args = [k, δ, gAddr, brOff, brVerts, clEdges, h, availA, wBuf, winFlow, resMeta, hdr] ∧
      v = outPtr + outCap ∧ out.length ≤ outCap ∧
      IsGenericFolioOutput G X.toFinset δ out⌝ *
      Assn.list gAddr G.encode *
      minorModelAssn brOff brVerts clEdges h M *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list resMeta [rowTbl, (allCanonicalRowSpecs k δ).length, incG, work2] *
      Assn.list rowTbl (rowTable k δ) *
      Wram.incAssn incG (incG + G.n + 1) (incG + G.n + 1 + (G.m + G.m)) G *
      Assn.block work2 (gfPhase3Space k δ G.n) *
      Assn.list outPtr out *
      Assn.block (outPtr + out.length) (outCap - out.length) *
      (hdr ↦ outPtr) * (hdr + 1 ↦ out.length)

/-- Step cost of `gfRunBuildEmit`: `O_{k, δ}(G.size + 1)`. -/
def gfRunBuildEmitCost (k δ n m h : ℕ) : ℕ :=
  let K := k + δ
  gfBranchForestCost n m K + gfAssembleCliqueCost n h K + gfEmitAllRowsCost k δ n + 420

set_option maxHeartbeats 400000 in
theorem gfRunBuildEmit_meets {w k δ : ℕ} {p : Program} {f runBuildP runEmitP : ℕ}
    (hp : p.procs[f]? = some (gfRunBuildEmit runBuildP runEmitP))
    (hbuild : Meets w p runBuildP ((gfRunBuildSpec w k δ).withCost fun x _ =>
      gfRunBuildCost k δ x.1.n x.1.m x.2.2.1))
    (hemit : Meets w p runEmitP ((gfRunEmitSpec w k δ).withCost fun x _ =>
      gfRunEmitCost k δ x.1.n)) :
    Meets w p f ((gfRunBuildEmitSpec w k δ).withCost fun x _ =>
      gfRunBuildEmitCost k δ x.1.n x.1.m x.2.2.1) := by
  sep_enter ⟨G, M, h, X, avail, S, ps, rowTbl, incG, work2⟩
    with hG hMod hMnd hSlt havail hWnd hWdisjX hps_len hXcard hS_len hps
      hwin_w hrowTbl_fit hincG_fit hwork2_fit hres_fit hhdr_fit hg_fit hMe_w hnr_w hKK_w
  sep_apply Wram.list_encode_eq gAddr G
  sep_step; sep_step -- n, m
  sep_apply (Wram.list_encode_eq gAddr G).symm
  sep_step; sep_step; sep_step; sep_step -- rowTbl, numRows, incG, work2
  have hrt_eq : rowTbl_1 = rowTbl := by simpa using hrowTbl_1
  have hnr_eq : numRows = (allCanonicalRowSpecs k δ).length := by simpa using hnumRows
  have hig_eq : incG_1 = incG := by simpa using hincG_1
  have hw2_eq : work2_1 = work2 := by simpa using hwork2_1
  clear hrowTbl_1 hnumRows hincG_1 hwork2_1
  rcases hrt_eq.symm with rfl; rcases hnr_eq.symm with rfl
  rcases hig_eq.symm with rfl; rcases hw2_eq.symm with rfl
  sep_step from (G, M, h, X, avail, S, ps, incG, work2) -- runBuildP
  sep_step from ⟨G, X.toFinset, C, cVTailOut, cTTailOut, om1, rowTbl, work2⟩ -- runEmitP
  refine SE.ret (EvalsTo.reg 19) (by rfl : (((Expr.reg 19).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  unfold gfRunBuildEmitSpec; dsimp only [Spec.withCost]
  sep_exists gAddr, brOff, brVerts, clEdges, availA, wBuf, winFlow, resMeta, hdr, out
  · unfold gfRunBuildEmitCost gfRunBuildCost gfRunEmitCost; dsimp only; push_cast; wr_omega
  · simpa [argRegs] using hv

end

end MinorDecomp
