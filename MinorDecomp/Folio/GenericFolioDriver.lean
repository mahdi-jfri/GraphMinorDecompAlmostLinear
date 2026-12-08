module

public import MinorDecomp.Folio.GenericFolioEmit
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1 and Phase 2-prep drivers for `[KPS, Lemma 8.1]`

This file defines the space/budget formulas, the parameter-free driver procedures
(`gfRunFind`, `gfPrepPhase2`, `gfRunBuildEmit`, `gfEntry`), and verifies `gfRunFind_meets` and
`gfPrepPhase2_meets`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 3: Parameter-free linear-space & linear-time driver for `[KPS, Lemma 8.1]` -/

/-- Exact scratch-space words for Phase 1 (runtime `subTable` generation + witnessing-clique search). -/
def gfFindSpace (k δ n m : ℕ) : ℕ :=
  let K := k + δ
  let h' := 2 * k + δ
  let numSub := (subsetsOfSize h' K).length
  K + numSub * K + 4 * n + (m + m) + h' + 4 + numSub * trySliceSize n m

/-- Exact scratch-space words for Phase 2 preparation (`rowTable` generation + `G` incidence arrays). -/
def gfPrepPhase2Space (k δ n m : ℕ) : ℕ :=
  gfRowGenScratch k δ + 2 + (rowTable k δ).length + (n + 1 + (m + m) + (m + m))

/-- Exact scratch-space words for Phase 2+3 working arrays (branch forest, clique assembly, row emission). -/
def gfPhase3Space (k δ n : ℕ) : ℕ :=
  let K := k + δ
  6 * n + 7 * K + k + K * K + 6

/-- Exact scratch-space words for Phase 2 + Phase 3 (runtime `rowTable` generation,
branch forest, clique assembly, and row-emission scratch). -/
def gfBuildEmitSpace (k δ n m : ℕ) : ℕ :=
  gfPrepPhase2Space k δ n m + gfPhase3Space k δ n

/-- Explicit computable time/space multiplier `C(k, δ)` for `genericFolioMod`: the entry procedure
runs in at most `genericFolioBudConst k δ * (G.size + 1)` steps and words of heap space. -/
def genericFolioBudConst (k δ : ℕ) : ℕ :=
  let K := k + δ
  let numSubB := gfNumSubBound k δ
  let numRowsB := gfNumRowsBound k δ
  let rowTblB := gfRowTblBound k δ
  gfGenRowTableCost k δ +
  gfRowGenScratch k δ +
  rowTblB +
  2 ^ (K * K) +
  numSubB * (2000 * (k + 1) + 300 * K + 900) +
  numRowsB * (200 * K * K + 1200 * K + 3000) +
  100 * K * K + 1200 * K + 5000

theorem primrec_genericFolioBudConst : Primrec₂ genericFolioBudConst := by
  unfold genericFolioBudConst gfRowGenScratch
  have hK : Primrec₂ (fun k δ : ℕ => k + δ) := Primrec.nat_add
  have hK2 : Primrec₂ (fun k δ : ℕ => (k + δ) * (k + δ)) := Primrec.nat_mul.comp hK hK
  have hscr : Primrec₂ (fun k δ : ℕ =>
      k + (2 * (k + δ) + 2) + (k + δ) * (k + δ) + (k + δ) * (k + δ) + (k + δ) * (k + δ) + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp Primrec.fst
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hK) (Primrec.const 2)))
            hK2)
          hK2)
        hK2)
      (Primrec.const 2)
  have hpow : Primrec₂ (fun k δ : ℕ => 2 ^ ((k + δ) * (k + δ))) :=
    primrec_nat_pow.comp (Primrec.const 2) hK2
  have hsubT : Primrec₂ (fun k δ : ℕ =>
      gfNumSubBound k δ * (2000 * (k + 1) + 300 * (k + δ) + 900)) :=
    Primrec.nat_mul.comp primrec_gfNumSubBound
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2000) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
          (Primrec.nat_mul.comp (Primrec.const 300) hK))
        (Primrec.const 900))
  have hrowT : Primrec₂ (fun k δ : ℕ =>
      gfNumRowsBound k δ * (200 * (k + δ) * (k + δ) + 1200 * (k + δ) + 3000)) :=
    Primrec.nat_mul.comp primrec_gfNumRowsBound
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 200) hK) hK)
          (Primrec.nat_mul.comp (Primrec.const 1200) hK))
        (Primrec.const 3000))
  have hlin : Primrec₂ (fun k δ : ℕ => 100 * (k + δ) * (k + δ)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 100) hK) hK
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp primrec_gfGenRowTableCost hscr)
                primrec_gfRowTblBound)
              hpow)
            hsubT)
          hrowT)
        hlin)
      (Primrec.nat_mul.comp (Primrec.const 1200) hK))
    (Primrec.const 5000)

theorem computable_genericFolioBudConst :
    Computable fun x : ℕ × ℕ => genericFolioBudConst x.1 x.2 :=
  primrec_genericFolioBudConst.to_comp

/-- Parameter-free Phase 1 driver: generates `subTable k δ` at run time, marks `X`, collects
`2k + δ` available branches, runs `gfFindWitness` inside `scratch[0 .. gfFindSpace)`, and writes
`[avail, wBuf, winFlow, s2]` into `resMeta[0..3]`. -/
wram_def gfRunFind (genSubP fillP markXP availP findP : ℕ)
    (k, δ, gAddr, xAddr, brOff, brVerts, h, scratch, resMeta) {
  n := mem[gAddr]
  m := mem[gAddr + 1]
  K := k + δ
  h' := 2 * k + δ
  curBuf := scratch
  subTbl := curBuf + K
  numSub := genSubP(h', K, subTbl, curBuf)
  markX := subTbl + numSub * K
  markV := markX + n
  avail := markV + n
  rep := avail + h'
  markB := rep + n
  cgBuf := markB + n
  outMeta := cgBuf + (2 + (m + m))
  hptr := outMeta + 2
  x := markXP(xAddr, k, markX)
  x := fillP(markV, n, 1)
  x := availP(brOff, brVerts, h, h', markX, avail)
  x := findP(gAddr, n, m, brOff, brVerts, avail, subTbl,
             numSub, K,
             markX, markV, k, rep, markB, cgBuf, hptr, outMeta)
  winIdx := mem[outMeta]
  winFlow := mem[outMeta + 1]
  wBuf := subTbl + winIdx * K
  slSz := 15 * n + 4 * m + 6
  s2 := hptr + numSub * slSz
  mem[resMeta] := avail
  mem[resMeta + 1] := wBuf
  mem[resMeta + 2] := winFlow
  mem[resMeta + 3] := s2
  return 0
}

/-- Parameter-free Phase 2 preparation driver: generates `rowTable k δ` at run time, builds
incidence arrays of `G`, and writes `[rowTbl, numRows, incG, work2]` into `resMeta[0..3]`. -/
wram_def gfPrepPhase2 (genRowP incBuildP : ℕ) (k, δ, gAddr, s2, resMeta) {
  n := mem[gAddr]
  m := mem[gAddr + 1]
  K := k + δ
  rowScr := s2
  rowMeta := rowScr + (k + (2 * K + 2) + K * K + K * K + K * K + 2)
  rowTbl := rowMeta + 2
  x := genRowP(k, δ, rowTbl, rowScr, rowMeta)
  rowTblLen := mem[rowMeta]
  numRows := mem[rowMeta + 1]
  incG := rowTbl + rowTblLen
  x := incBuildP(gAddr, incG)
  work2 := incG + n + 1 + (m + m) + (m + m)
  mem[resMeta] := rowTbl
  mem[resMeta + 1] := numRows
  mem[resMeta + 2] := incG
  mem[resMeta + 3] := work2
  return 0
}

/-- Phase 2 branch-forest and clique-assembly driver: computes the branch spanning forest and
assembles `CliqueData` in `work2[0 .. gfPhase3Space)`. -/
wram_def gfRunBuild (forestP assembleP : ℕ)
    (k, δ, n, m, brOff, brVerts, clEdges, h, avail, wBuf, winFlow, incG, work2) {
  K := k + δ
  bG := incG + n + 1
  eG := bG + (m + m)
  vis := work2 + n
  vOff := vis + n
  vBuf := vOff + (K + 1)
  teOff := vBuf + n
  teBuf := teOff + (K + 1)
  matched := teBuf + n
  slotToT := matched + K
  namesA := slotToT + K
  cVOff := namesA + k
  cVBuf := cVOff + (K + 1)
  cTOff := cVBuf + n
  cTBuf := cTOff + (K + 1)
  joinMat := cTBuf + n
  headBuf := joinMat + K * K
  om2 := headBuf + K
  x := forestP(incG, bG, eG, n, brOff, brVerts, avail, wBuf, K,
               work2, vis, vOff, vBuf, teOff, teBuf, om2)
  x := assembleP(avail, wBuf, clEdges, h, k, K,
                 work2, vOff, vBuf, teOff, teBuf, winFlow,
                 matched, slotToT, namesA, cVOff, cVBuf, cTOff, cTBuf, joinMat, om2)
  return 0
}

/-- Phase 3 row-model emission driver: emits all canonical row models at `outPtr := work2 + gfPhase3Space`,
writes `(outPtr, outLen)` to `hdr[0..1]`, and returns `outPtr + outCap`. -/
wram_def gfRunEmit (emitAllP : ℕ)
    (k, δ, n, rowTbl, numRows, work2, hdr) {
  K := k + δ
  cVOff := work2 + 4 * n + 4 * K + k + 2
  cVBuf := cVOff + (K + 1)
  cTOff := cVBuf + n
  cTBuf := cTOff + (K + 1)
  joinMat := cTBuf + n
  headBuf := joinMat + K * K
  om2 := headBuf + K
  outPtr := om2 + 2
  outCap := numRows * (2 * n + 4 * K + K * K + 10) + 1
  outLen := emitAllP(K, numRows, rowTbl,
                     cVOff, cVBuf, cTOff, cTBuf, joinMat, headBuf, outPtr, om2)
  mem[hdr] := outPtr
  mem[hdr + 1] := outLen
  v := outPtr + outCap
  return v
}

/-- Parameter-free Phase 2 + Phase 3 emission driver: reads `[rowTbl, numRows, incG, work2]` from
`resMeta[0..3]`, runs `gfRunBuild` and `gfRunEmit`, and returns `outPtr + outCap`. -/
wram_def gfRunBuildEmit (runBuildP runEmitP : ℕ)
    (k, δ, gAddr, brOff, brVerts, clEdges, h, avail, wBuf, winFlow, resMeta, hdr) {
  n := mem[gAddr]
  m := mem[gAddr + 1]
  rowTbl := mem[resMeta]
  numRows := mem[resMeta + 1]
  incG := mem[resMeta + 2]
  work2 := mem[resMeta + 3]
  x := runBuildP(k, δ, n, m, brOff, brVerts, clEdges, h, avail, wBuf, winFlow, incG, work2)
  v := runEmitP(k, δ, n, rowTbl, numRows, work2, hdr)
  return v
}

/-- Parameter-free top-level entry procedure of `genericFolioMod`: allocates `resMeta` at `hp + 2`
and Phase 1 scratch at `hp + 6`, runs `gfRunFind`, loads `[avail, wBuf, winFlow, s2]`, runs
`gfPrepPhase2` and `gfRunBuildEmit` (writing the 2-word header `(outPtr, outLen)` at `hp, hp + 1`),
and returns `v`. -/
wram_def gfEntry (runFindP prepPhase2P runBuildEmitP : ℕ)
    (k, δ, gAddr, xAddr, brOff, brVerts, clEdges, h, hp) {
  resMeta := hp + 2
  scratch := hp + 6
  x := runFindP(k, δ, gAddr, xAddr, brOff, brVerts, h, scratch, resMeta)
  avail := mem[resMeta]
  wBuf := mem[resMeta + 1]
  winFlow := mem[resMeta + 2]
  s2 := mem[resMeta + 3]
  x := prepPhase2P(k, δ, gAddr, s2, resMeta)
  v := runBuildEmitP(k, δ, gAddr, brOff, brVerts, clEdges, h, avail, wBuf, winFlow, resMeta, hp)
  return v
}

lemma free_eq_tank_mul_debt (a sz : ℕ) :
    Assn.free a sz = Assn.tank a (sz + 0) * $ (-(sz : ℤ)) := by
  simp only [Assn.tank, Nat.add_zero, mul_assoc, Assn.credits_mul_credits_neg, mul_one]

lemma block_mul_block {a n m a' : ℕ} (h : a' = a + n) :
    Assn.block a n * Assn.block a' m = Assn.block a (n + m) := by
  subst h; rw [← Assn.block_add]

/-! ### Verification of `gfRunFind`, `gfRunBuildEmit`, and `gfEntry` -/

/-- Memory state returned by `gfRunFind`: keeps `subTbl`, `avail`, and `winFlow` live as lists
while collapsing the remaining Phase 1 scratch into `Assn.block`s. -/
def gfFindOutAssn (k δ : ℕ) (G : Graph) (M : MinorModel) (X : List ℕ) (h : ℕ)
    (scratch winIdx : ℕ) (winOut : List ℕ) : Assn :=
  let K := k + δ
  let h' := 2 * k + δ
  let subs := subsetsOfSize h' K
  let avail := availPrefix M X.toFinset h' h
  let slSz := trySliceSize G.n G.m
  let incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let subTbl := scratch + K
  let markX := subTbl + subs.length * K
  let availA := markX + G.n + G.n
  let rep := availA + h'
  let outMeta := rep + G.n + G.n + (2 + (G.m + G.m))
  let hptr := outMeta + 2
  let winFlow := hptr + winIdx * slSz + incSz
  Assn.block scratch K *
  Assn.list subTbl subs.flatten *
  Assn.block markX (G.n + G.n) *
  Assn.list availA avail *
  Assn.block rep (G.n + G.n + (2 + (G.m + G.m)) + 2) *
  Assn.block hptr (winIdx * slSz + incSz) *
  Assn.list winFlow winOut *
  Assn.block (winFlow + winOut.length) (Flow.flowSpace G.n - winOut.length) *
  Assn.block (hptr + (winIdx + 1) * slSz) ((subs.length - (winIdx + 1)) * slSz)

/-- Specification of `gfRunFind`. -/
def gfRunFindSpec (w k δ : ℕ) : Spec (Graph × List ℕ × ℕ × MinorModel) where
  pre := fun (G, X, h, M) args =>
    ⨆ (gAddr : ℕ) (xAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (scratch : ℕ) (resMeta : ℕ),
    ⌜args = [k, δ, gAddr, xAddr, brOff, brVerts, h, scratch, resMeta] ∧
      G.IsValid ∧ X.length = k ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      3 * k + δ ≤ h ∧ IsWellLinkedClique G X.toFinset h M ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      scratch + gfFindSpace k δ G.n G.m < 2 ^ w ∧
      resMeta + 4 < 2 ^ w ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      (2 * k + δ) + (k + δ) + 2 < 2 ^ w ∧
      (subsetsOfSize (2 * k + δ) (k + δ)).length + 1 < 2 ^ w ∧
      15 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list xAddr X *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.free scratch (gfFindSpace k δ G.n G.m) *
      Assn.free resMeta 4
  post := fun (G, X, h, M) args r =>
    let K := k + δ
    let h' := 2 * k + δ
    let subs := subsetsOfSize h' K
    let avail := availPrefix M X.toFinset h' h
    let slSz := trySliceSize G.n G.m
    let incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
    ⨆ (gAddr : ℕ) (xAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (scratch : ℕ) (resMeta : ℕ)
      (winIdx : ℕ) (winOut : List ℕ) (ps : List Path),
    let subTbl := scratch + K
    let availA := subTbl + subs.length * K + G.n + G.n
    let wBuf := subTbl + winIdx * K
    let hptr := availA + h' + G.n + G.n + (2 + (G.m + G.m)) + 2
    let winFlow := hptr + winIdx * slSz + incSz
    let s2 := scratch + gfFindSpace k δ G.n G.m
    let W := (subs.getD winIdx []).map (avail.getD · 0)
    ⌜args = [k, δ, gAddr, xAddr, brOff, brVerts, h, scratch, resMeta] ∧ r = 0 ∧
      winIdx < subs.length ∧ avail.length = h' ∧
      winOut.length ≤ 3 * G.n + 3 ∧ ps.length = k ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X.toFinset : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      winOut = 0 :: ps.length :: ps.flatMap Path.encode⌝ *
      Assn.list gAddr G.encode *
      Assn.list xAddr X *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list resMeta [availA, wBuf, winFlow, s2] *
      gfFindOutAssn k δ G M X h scratch winIdx winOut

/-- Step cost of `gfRunFind`: `O_{k, δ}(G.size + 1)`. -/
def gfRunFindCost (k δ n m : ℕ) : ℕ :=
  let K := k + δ
  let h' := 2 * k + δ
  let numSub := (subsetsOfSize h' K).length
  gfGenSubTableCost h' K + (40 * k + 20) + (14 * n + 10) + (115 * n + 40) +
    gfFindWitnessCost n m k δ + numSub * trySliceSize n m + 300

private lemma free_split_find (k δ n m scratch : ℕ) :
    let K := k + δ
    let h' := 2 * k + δ
    let numSub := (subsetsOfSize h' K).length
    let p0 := scratch + K
    let p1 := p0 + numSub * K
    let p2 := p1 + n
    let p3 := p2 + n
    let p4 := p3 + h'
    let p5 := p4 + n
    let p6 := p5 + n
    let p7 := p6 + (2 + (m + m))
    let p8 := p7 + 2
    Assn.free scratch (gfFindSpace k δ n m) =
      Assn.free scratch K *
      Assn.free p0 (numSub * K) *
      Assn.list p1 (List.replicate n 0) *
      Assn.list p2 (List.replicate n 0) *
      Assn.list p3 (List.replicate h' 0) *
      Assn.list p4 (List.replicate n 0) *
      Assn.list p5 (List.replicate n 0) *
      Assn.list p6 (List.replicate (2 + (m + m)) 0) *
      Assn.free p7 2 *
      Assn.free p8 (numSub * trySliceSize n m) := by
  dsimp only [gfFindSpace]
  wr_set K := k + δ; wr_set h' := 2 * k + δ; wr_set numSub := (subsetsOfSize h' K).length
  have hsum : K + numSub * K + 4 * n + (m + m) + h' + 4 + numSub * trySliceSize n m =
      K + (numSub * K + (n + (n + (h' + (n + (n + ((2 + (m + m)) + (2 + numSub * trySliceSize n m)))))))) := by wr_omega
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add,
    Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Assn.free, Nat.add_assoc]
  ac_rfl

set_option maxHeartbeats 1200000 in
theorem gfRunFind_meets {w k δ : ℕ} {p : Program} {f genSubP fillP markXP availP findP : ℕ}
    (hp : p.procs[f]? = some (gfRunFind genSubP fillP markXP availP findP))
    (hgenSub : Meets w p genSubP ((gfGenSubTableSpec w).withCost fun x _ => gfGenSubTableCost x.1 x.2))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w p markXP (gfMarkXSpec.withCost fun x _ => 40 * x.1.length + 20))
    (havail : Meets w p availP (gfCollectAvailSpec.withCost fun x _ =>
      45 * start (fun i => x.1.branch.getD i []) x.2.1 + 70 * x.2.1 + 40))
    (hfind : Meets w p findP ((gfFindWitnessSpec w).withCost fun x _ =>
      gfFindWitnessCost x.1.n x.1.m x.2.2.2.1.length x.2.2.2.2.1)) :
    Meets w p f ((gfRunFindSpec w k δ).withCost fun x _ =>
      gfRunFindCost k δ x.1.n x.1.m) := by
  sep_enter ⟨G, X, h, M⟩ with hG hXlen hXnd hXlt hh hM hMnd hscr_fit hres_fit hg_fit hh'K_w hsub1_w hw15
  subst hXlen
  wr_set K := X.length + δ; wr_set h' := 2 * X.length + δ; wr_set subs := subsetsOfSize h' K
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hts_eq : trySliceSize G.n G.m = 15 * G.n + 4 * G.m + 6 := by
    unfold trySliceSize Flow.flowSpace; wr_omega
  have hscr_fit' : scratch + (K + subs.length * K + 4 * G.n + (G.m + G.m) + h' + 4 +
      subs.length * trySliceSize G.n G.m) < 2 ^ w := hscr_fit
  have hsub_pos : 1 ≤ subs.length := by
    have hmem : List.range K ∈ subsetsOfSize h' K := by
      rw [mem_subsetsOfSize_iff]
      refine ⟨List.length_range, List.pairwise_lt_range, fun x hx => ?_⟩
      rw [List.mem_range] at hx; dsimp only [K, h'] at *; wr_omega
    exact List.length_pos_of_mem hmem
  have hsl_le_mul : 15 * G.n + 4 * G.m + 6 ≤ subs.length * trySliceSize G.n G.m := by
    rw [← hts_eq]; exact Nat.le_mul_of_pos_left _ hsub_pos
  have hsub_w : subs.length < 2 ^ w := by wr_omega
  have hM_vlt : ∀ i < h, ∀ v ∈ M.branch.getD i [], v < G.n := fun i hi v hv => hM.1.2.2.1 i hi v hv
  have hscr_fit_mix : scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n +
      (2 + (G.m + G.m)) + 2 + subs.length * trySliceSize G.n G.m < 2 ^ w := by wr_omega
  have hscr_fit_raw : scratch + (X.length + δ) + (subsetsOfSize h' K).length * (X.length + δ) +
      G.n + G.n + (2 * X.length + δ) + G.n + G.n + (2 + (G.m + G.m)) + 2 +
      (subsetsOfSize h' K).length * (15 * G.n + 4 * G.m + 6) < 2 ^ w := by
    rw [← hts_eq]; exact hscr_fit_mix
  have hgenSub_tblW : scratch + (X.length + δ) + (subsetsOfSize h' K).length * K < 2 ^ w := by
    dsimp only [K, h', subs] at hscr_fit' ⊢; wr_omega
  have hh_le_n : h ≤ G.n := h_le_n_of_cliqueModel hM.1
  have hstart_le_n : start (fun i => M.branch.getD i []) h ≤ G.n := start_branch_le_n hM.1 hMnd
  have havail_ge : h' ≤ ((List.range h).filter fun b => decide (Disjoint (M.branch.getD b []).toFinset X.toFinset)).length := by
    have hcardX : X.toFinset.card = X.length := List.toFinset_card_of_nodup hXnd
    have hdisj_sub :
        (Finset.range h \ (Finset.range h).filter fun b => ¬ Disjoint (M.branch.getD b []).toFinset X.toFinset) ⊆
          ((List.range h).filter fun b => decide (Disjoint (M.branch.getD b []).toFinset X.toFinset)).toFinset := by
      intro b hb
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and, not_not,
        List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb ⊢
      exact ⟨hb.1, hb.2 hb.1⟩
    have hhit_le : ((Finset.range h).filter fun b => ¬ Disjoint (M.branch.getD b []).toFinset X.toFinset).card ≤ X.length := by
      let hitF := (Finset.range h).filter fun b => ¬ Disjoint (M.branch.getD b []).toFinset X.toFinset
      have hpick : ∀ b : hitF, ∃ x ∈ X.toFinset, x ∈ (M.branch.getD b.1 []).toFinset := by
        intro ⟨b, hb⟩
        have hnd := (Finset.mem_filter.mp hb).2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨x, hxB, hxX⟩; exact ⟨x, hxX, hxB⟩
      choose f hfX hfB using hpick
      have hinj : Function.Injective fun b : hitF => (⟨f b, hfX b⟩ : X.toFinset) := by
        intro b1 b2 heq
        by_contra hne
        have hval : f b1 = f b2 := congrArg Subtype.val heq
        have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp b1.2).1
        have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp b2.2).1
        exact Set.disjoint_left.mp (hM.1.2.2.2.2.1 b1.1 h1lt b2.1 h2lt (fun h => hne (Subtype.ext h)))
          (List.mem_toFinset.mp (hfB b1)) (hval ▸ List.mem_toFinset.mp (hfB b2))
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle
      change hitF.card ≤ X.length; wr_omega
    have hnd_f := List.Nodup.filter (fun b => decide (Disjoint (M.branch.getD b []).toFinset X.toFinset)) (List.nodup_range (n := h))
    rw [← List.toFinset_card_of_nodup hnd_f]
    have hcard_sdiff := Finset.card_sdiff_of_subset (Finset.filter_subset (fun b => ¬ Disjoint (M.branch.getD b []).toFinset X.toFinset) (Finset.range h))
    have hle := Finset.card_le_card hdisj_sub
    rw [hcard_sdiff, Finset.card_range] at hle; wr_omega
  have havail_len : (availPrefix M X.toFinset h' h).length = h' := by
    unfold availPrefix; rw [List.length_take_of_le havail_ge]
  -- Split `Assn.free scratch (gfFindSpace ...)` and `G.encode` header
  sep_apply free_split_find X.length δ G.n G.m scratch
  sep_apply Wram.list_encode_eq gAddr G
  sep_apply Assn.free_le_block (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m))) 2
  have hres0 : Assn.free resMeta 4 = Assn.list resMeta [0, 0, 0, 0] := rfl
  sep_apply hres0
  -- Execute pointer setup and runtime `subTable` generation
  sep_step; sep_step -- n, m
  sep_apply (Wram.list_encode_eq gAddr G).symm
  sep_step; try subst K_1 -- K := k + δ
  sep_step; try subst h'_1 -- h' := 2 * k + δ
  sep_step -- curBuf := scratch
  sep_step; try subst subTbl -- subTbl := curBuf + K
  sep_step from (h', K) -- numSub := genSubP(h', K, subTbl, curBuf)
  subst numSub
  sep_step; subst markX
  sep_step; subst markV
  sep_step; subst avail
  sep_step; subst rep
  sep_step; subst markB
  sep_step; subst cgBuf
  sep_step; subst outMeta
  sep_step; subst hptr
  sep_step from (X, G.n) -- markXP
  sep_step from (List.replicate G.n 0, 1) -- fillP(markV, n, 1)
  sep_step from (M, h, h', X, G.n) -- availP
  sep_apply free_eq_tank_mul_debt
    (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2)
    (subs.length * trySliceSize G.n G.m)
  sep_step from (G, M, h, X, δ, 0) -- findP
  have hwin_lt : winIdx < subs.length := by assumption
  have hwi_K : winIdx * K ≤ subs.length * K := Nat.mul_le_mul_right K (by wr_omega)
  have hwi_K_raw : winIdx * (X.length + δ) ≤ (subsetsOfSize h' K).length * (X.length + δ) := hwi_K
  have hwi_sl : (winIdx + 1) * trySliceSize G.n G.m ≤ subs.length * trySliceSize G.n G.m :=
    Nat.mul_le_mul_right _ (by wr_omega)
  sep_step -- winIdx := mem[outMeta]
  have hwi_eq : winIdx_1 = winIdx := by simpa using hwinIdx_1
  subst winIdx_1
  sep_step -- winFlow := mem[outMeta + 1]
  have hwf_eq : winFlow = scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n +
      (2 + (G.m + G.m)) + 2 + winIdx * trySliceSize G.n G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
    simpa [K, h', subs] using hwinFlow
  subst winFlow
  sep_step; subst wBuf -- wBuf := subTbl + winIdx * K
  sep_step; subst slSz -- slSz := 15 * n + 4 * m + 6
  have hs2_eq : scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2 +
      subs.length * (15 * G.n + 4 * G.m + 6) = scratch + gfFindSpace X.length δ G.n G.m := by
    unfold gfFindSpace; rw [hts_eq]; dsimp only [K, h', subs]; wr_omega
  sep_step; subst s2 -- s2 := hptr + numSub * slSz
  sep_step -- mem[resMeta] := avail
  sep_step -- mem[resMeta + 1] := wBuf
  sep_step -- mem[resMeta + 2] := winFlow
  sep_step -- mem[resMeta + 3] := s2
  -- Collapse remaining unused tank and scratch blocks into `gfFindOutAssn`
  have htank_blk : ∀ (a sz : ℕ), Assn.tank a sz ≤ Assn.block a sz * Assn.gc := fun a sz => by
    rw [Assn.tank]
    exact Assn.mul_le_mul_of_le (Assn.free_le_block a sz) (Assn.credits_le_gc (Int.natCast_nonneg sz))
  sep_apply htank_blk _ _
  have hblk_mXV : Assn.list (scratch + K + subs.length * K) (setMarksList X (List.replicate G.n 0)) *
      Assn.list (scratch + K + subs.length * K + G.n) (List.replicate G.n 1) ≤
      Assn.block (scratch + K + subs.length * K) (G.n + G.n) := by
    rw [Assn.block_add]
    exact Assn.mul_le_mul_of_le (Assn.list_le_block (by simp [length_setMarksList]))
      (Assn.list_le_block (by simp))
  have hblk_rmco : Assn.block (scratch + K + subs.length * K + G.n + G.n + h') G.n *
      Assn.block (scratch + K + subs.length * K + G.n + G.n + h' + G.n) G.n *
      Assn.block (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n) (2 + (G.m + G.m)) *
      Assn.list (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)))
        [winIdx, scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2 +
          winIdx * trySliceSize G.n G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m))] ≤
      Assn.block (scratch + K + subs.length * K + G.n + G.n + h') (G.n + G.n + (2 + (G.m + G.m)) + 2) := by
    calc _ ≤ Assn.block (scratch + K + subs.length * K + G.n + G.n + h') G.n *
            Assn.block (scratch + K + subs.length * K + G.n + G.n + h' + G.n) G.n *
            Assn.block (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n) (2 + (G.m + G.m)) *
            Assn.block (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m))) 2 := by
              exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)
      _ = _ := by
            rw [block_mul_block (by wr_omega), block_mul_block (by wr_omega), block_mul_block (by wr_omega)]
  sep_apply hblk_mXV
  sep_apply hblk_rmco
  sep_apply (congrArg (Assn.block
    (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) +
      2 + (winIdx + 1) * trySliceSize G.n G.m))
    (Nat.add_zero ((subs.length - (winIdx + 1)) * trySliceSize G.n G.m)))
  have hres_eq :
      ([0, 0, 0, 0].set 0 (scratch + K + subs.length * K + G.n + G.n)
        |>.set 1 (scratch + K + winIdx * K)
        |>.set 2 (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2 +
          winIdx * trySliceSize G.n G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m)))
        |>.set 3 (scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2 +
          subs.length * (15 * G.n + 4 * G.m + 6))) =
      [scratch + K + subs.length * K + G.n + G.n,
       scratch + K + winIdx * K,
       scratch + K + subs.length * K + G.n + G.n + h' + G.n + G.n + (2 + (G.m + G.m)) + 2 +
         winIdx * trySliceSize G.n G.m + (G.n + 1 + (G.m + G.m) + (G.m + G.m)),
       scratch + gfFindSpace X.length δ G.n G.m] := by
    simp [List.set, hs2_eq]
  sep_apply (congrArg (Assn.list resMeta) hres_eq)
  refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  unfold gfRunFindSpec gfFindOutAssn; dsimp only
  sep_exists gAddr, xAddr, brOff, brVerts, scratch, resMeta, winIdx, winOut, ps
  unfold gfRunFindCost; dsimp only; dsimp only [K, h', subs] at *
  simp only [List.length_replicate]; push_cast; wr_omega

/-- Specification of `gfPrepPhase2`. -/
def gfPrepPhase2Spec (w k δ : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, oldMeta) args =>
    ⨆ (gAddr : ℕ) (s2 : ℕ) (resMeta : ℕ),
    ⌜args = [k, δ, gAddr, s2, resMeta] ∧
      G.IsValid ∧ oldMeta.length = 4 ∧
      s2 + gfPrepPhase2Space k δ G.n G.m < 2 ^ w ∧
      resMeta + 4 < 2 ^ w ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      (allCanonicalRowSpecs k δ).length + 2 ^ ((k + δ) * (k + δ)) + 2 < 2 ^ w ∧
      (k + δ) * (k + δ) + 4 * (k + δ) + 10 < 2 ^ w⌝ *
    Assn.list gAddr G.encode *
    Assn.free s2 (gfPrepPhase2Space k δ G.n G.m) *
    Assn.list resMeta oldMeta
  post := fun (G, _) args r =>
    let rScr := gfRowGenScratch k δ
    let rLen := (rowTable k δ).length
    let nRows := (allCanonicalRowSpecs k δ).length
    ⨆ (gAddr : ℕ) (s2 : ℕ) (resMeta : ℕ),
    let rowTbl := s2 + rScr + 2
    let incG := rowTbl + rLen
    let work2 := s2 + gfPrepPhase2Space k δ G.n G.m
    ⌜args = [k, δ, gAddr, s2, resMeta] ∧ r = 0⌝ *
    Assn.list gAddr G.encode *
    Assn.block s2 (rScr + 2) *
    Assn.list rowTbl (rowTable k δ) *
    Wram.incAssn incG (incG + G.n + 1) (incG + G.n + 1 + (G.m + G.m)) G *
    Assn.list resMeta [rowTbl, nRows, incG, work2]

/-- Step cost of `gfPrepPhase2`. -/
def gfPrepPhase2Cost (k δ n m : ℕ) : ℕ :=
  gfGenRowTableCost k δ + (n + 1 + (m + m) + (m + m)) + Wram.incBuildCost n m + 200

private lemma free_split_prepPhase2 (k δ n m s2 : ℕ) :
    let rScr := gfRowGenScratch k δ
    let rLen := (rowTable k δ).length
    let incSz := n + 1 + (m + m) + (m + m)
    Assn.free s2 (gfPrepPhase2Space k δ n m) =
      Assn.free s2 rScr * Assn.free (s2 + rScr) 2 * Assn.free (s2 + rScr + 2) rLen *
      Assn.free (s2 + rScr + 2 + rLen) incSz := by
  dsimp only [gfPrepPhase2Space]
  wr_set rScr := gfRowGenScratch k δ; wr_set rLen := (rowTable k δ).length
  wr_set incSz := n + 1 + (m + m) + (m + m)
  have hsum : rScr + 2 + rLen + incSz = rScr + (2 + (rLen + incSz)) := by wr_omega
  rw [hsum, Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Assn.free, Nat.add_assoc, mul_assoc]

set_option maxHeartbeats 800000 in
theorem gfPrepPhase2_meets {w k δ : ℕ} {p : Program} {f genRowP incBuildP : ℕ}
    (hp : p.procs[f]? = some (gfPrepPhase2 genRowP incBuildP))
    (hgenRow : Meets w p genRowP ((gfGenRowTableSpec w).withCost fun x _ => gfGenRowTableCost x.1 x.2))
    (hinc : Meets w p incBuildP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m)) :
    Meets w p f ((gfPrepPhase2Spec w k δ).withCost fun x _ => gfPrepPhase2Cost k δ x.1.n x.1.m) := by
  sep_enter ⟨G, oldMeta⟩ with hG holdLen hs2_fit hres_fit hg_fit hnr_w hKK_w
  wr_set K := k + δ; wr_set incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hs2_fit' : s2 + (gfRowGenScratch k δ + 2 + (rowTable k δ).length + incSz) < 2 ^ w := hs2_fit
  have hs2_raw : s2 + (k + (2 * (k + δ) + 2) + (k + δ) * (k + δ) + (k + δ) * (k + δ) + (k + δ) * (k + δ) + 2) < 2 ^ w := by
    unfold gfRowGenScratch at hs2_fit'; dsimp only at hs2_fit'; wr_omega
  sep_apply free_split_prepPhase2 k δ G.n G.m s2
  sep_apply Assn.free_le_block (s2 + gfRowGenScratch k δ) 2
  sep_apply Wram.list_encode_eq gAddr G
  sep_step; sep_step -- n, m
  sep_apply (Wram.list_encode_eq gAddr G).symm
  sep_step -- K := k + δ
  sep_step -- rowScr := s2
  sep_step -- rowMeta := rowScr + (...)
  have hrowMeta_eq : rowMeta = s2 + gfRowGenScratch k δ := by rw [hrowMeta]; rfl
  subst hrowMeta_eq
  sep_step; try subst rowTbl -- rowTbl := rowMeta + 2
  sep_step from (k, δ) -- genRowP
  clear hgenRow
  sep_step -- rowTblLen := mem[rowMeta]
  sep_step -- numRows := mem[rowMeta + 1]
  generalize hrScr_def : gfRowGenScratch k δ = rScr at *
  generalize hrLen_def : (rowTable k δ).length = rLen at *
  have hrowTblLen_eq : rowTblLen = rLen := by simpa using hrowTblLen
  have hnumRows_eq : numRows = (allCanonicalRowSpecs k δ).length := by simpa using hnumRows
  clear hrowTblLen hnumRows
  rcases hrowTblLen_eq.symm with rfl
  sep_step; subst incG -- incG := rowTbl + rLen
  wr_set pT := s2 + rScr + 2
  sep_apply free_eq_tank_mul_debt (pT + rLen) incSz
  sep_step from (G, 0) -- incBuildP
  clear hinc
  have htank_zero : Assn.tank (pT + rLen + incSz) 0 = 1 := by simp [Assn.tank]
  sep_apply htank_zero
  sep_step; subst work2 -- work2 := incG + n + 1 + 2m + 2m
  rcases oldMeta with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at holdLen
  sep_step -- mem[resMeta] := rowTbl
  sep_step -- mem[resMeta + 1] := numRows
  sep_step -- mem[resMeta + 2] := incG
  sep_step -- mem[resMeta + 3] := work2
  sep_apply (Assn.list_le_block (a := s2 + rScr) (n := 2) (by simp))
  sep_apply (block_mul_block (a := s2) (n := rScr) (m := 2) (a' := s2 + rScr) rfl)
  have hwork2_eq : pT + rLen + G.n + 1 + (G.m + G.m) + (G.m + G.m) =
      s2 + gfPrepPhase2Space k δ G.n G.m := by
    unfold gfPrepPhase2Space; rw [hrScr_def, hrLen_def]; dsimp only [pT]; wr_omega
  have hres_eq : ((([a0, a1, a2, a3].set 0 pT).set 1 numRows).set 2 (pT + rLen)).set 3
      (pT + rLen + G.n + 1 + (G.m + G.m) + (G.m + G.m)) =
      [pT, (allCanonicalRowSpecs k δ).length, pT + rLen, s2 + gfPrepPhase2Space k δ G.n G.m] := by
    simp [List.set, hnumRows_eq, hwork2_eq]
  sep_apply (congrArg (Assn.list resMeta) hres_eq)
  refine SE.ret (EvalsTo.const (by wr_omega)) (by rfl : (((Expr.const 0).size + 1 : ℕ) : ℤ) = 2) (c' := _) rfl ?_
  unfold gfPrepPhase2Spec; dsimp only [Spec.withCost]
  rw [hrScr_def, hrLen_def]
  sep_exists gAddr, s2, resMeta
  unfold gfPrepPhase2Cost; dsimp only [incSz]; push_cast; wr_omega

end

end MinorDecomp
