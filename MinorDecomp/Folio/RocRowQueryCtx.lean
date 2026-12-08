module

public import MinorDecomp.Folio.RocRowQueryDefs
import MinorDecomp.Wram.FastArithHook

/-!
# Context construction for runtime MSO₂ folio queries (`RocRowQueryCtx`)

Implements and verifies `rocQueryBuildCtx` (factored via `rocQueryPack5`, `rocQueryPackCtx`,
`rocQueryBuildInduced`, and `rocQueryBuildTdInc`), which builds `G' = inducedSubgraph J U`,
vertex/edge labels, mapped tree decomposition `D'`, incidence arrays of `G'`, and the 15-word
`ctx` array.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pack 5 words and pack the 15-word `ctx` array (`rocQueryPack5`, `rocQueryPackCtx`) -/

/-- Write 5 words into `p[0..4]` and return `p`. -/
wram_def rocQueryPack5 (p, a0, a1, a2, a3, a4) {
  mem[p] := a0
  mem[p + 1] := a1
  mem[p + 2] := a2
  mem[p + 3] := a3
  mem[p + 4] := a4
  return p
}

/-- Specification of `rocQueryPack5`. -/
def rocQueryPack5Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (p, a0, a1, a2, a3, a4) args =>
    ⌜args = [p, a0, a1, a2, a3, a4] ∧
      p + 5 < 2 ^ w ∧
      a0 < 2 ^ w ∧ a1 < 2 ^ w ∧ a2 < 2 ^ w ∧ a3 < 2 ^ w ∧ a4 < 2 ^ w⌝ *
    Assn.free p 5 *
    $ (50 : ℤ)
  post := fun (p, a0, a1, a2, a3, a4) args v =>
    ⌜args = [p, a0, a1, a2, a3, a4] ∧ v = p⌝ *
    Assn.list p [a0, a1, a2, a3, a4]

theorem rocQueryPack5_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some rocQueryPack5) :
    Meets w p f (rocQueryPack5Spec w) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4⟩ with hptrW ha0 ha1 ha2 ha3 ha4
  have hsplit : Assn.free ptr 5 =
      (ptr ↦ 0) * ((ptr + 1) ↦ 0) * ((ptr + 2) ↦ 0) * ((ptr + 3) ↦ 0) * ((ptr + 4) ↦ 0) := by
    rw [show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl]
    simp only [Assn.free_succ, Assn.free_zero, mul_one, mul_assoc]
  sep_apply hsplit
  sep_step -- mem[p] := a0
  sep_step -- mem[p + 1] := a1
  sep_step -- mem[p + 2] := a2
  sep_step -- mem[p + 3] := a3
  sep_step -- mem[p + 4] := a4
  have hfold : (ptr ↦ a0) * ((ptr + 1) ↦ a1) * ((ptr + 2) ↦ a2) * ((ptr + 3) ↦ a3) * ((ptr + 4) ↦ a4) =
      Assn.list ptr [a0, a1, a2, a3, a4] := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hfold
  sep_step -- return p

/-- Pure arithmetic formula for the 15-word `ctx` array from `(b, n, m, n', m', kBags, dLen, cur)`. -/
def rocCtxFields (b n m n' m' kBags dLen cur : ℕ) : List ℕ :=
  let eAddr := cur + n + 2
  let ovPtr := eAddr + m + m
  let oePtr := ovPtr + n
  let vlAddr := oePtr + m + n + n
  let elAddr := vlAddr + n'
  let boAddr := elAddr + m'
  let beAddr := boAddr + dLen + 1
  let teAddr := beAddr + dLen
  let oG := teAddr + dLen + 3
  let bG := oG + n' + 1
  let eG := bG + m' + m'
  [b, n', m', eAddr, vlAddr, elAddr, kBags, boAddr, beAddr, teAddr, oG, bG, eG, ovPtr, oePtr]

/-- Pure arithmetic formula for the `ctx` address from `(n, m, n', m', dLen, cur)`. -/
def rocCtxAddr (n m n' m' dLen cur : ℕ) : ℕ :=
  cur + 4 * n + 3 * m + 2 * n' + 5 * m' + 3 * dLen + 7

theorem rocCtxFields_eq_rocCtxWords (J : Graph) (U : Finset ℕ) (S : List ℕ) (D : TreeDecomp)
    (b a d' cur : ℕ) :
    let G' := inducedSubgraph J U
    let D' := renumberInducedTD U D
    rocCtxFields b J.n J.m G'.n G'.m D'.k D.encode.length cur =
      rocCtxWords (rocQueryCtxOf J U S D b a d' cur) := by
  dsimp only [rocCtxFields, rocCtxWords, rocQueryCtxOf]
  simp only [List.cons.injEq, and_true, true_and]
  repeat' constructor
  all_goals wr_omega

theorem rocCtxAddr_eq_sub (J : Graph) (G' : Graph) (dLen cur : ℕ) :
    rocCtxAddr J.n J.m G'.n G'.m dLen cur = cur + rocPreSp J G' dLen - 15 := by
  unfold rocCtxAddr rocPreSp; wr_omega

/-- Compute the 15 context fields from `(b, n, m, n', m', kBags, dLen, cur)` and pack them into
`ctx[0..14]` using three calls to `pack5P`, returning `ctx`. -/
wram_def rocQueryPackCtx (pack5P : ℕ) (b, n, m, n', m', kBags, dLen, cur) {
  eAddr := cur + n + 2
  ovPtr := eAddr + m + m
  oePtr := ovPtr + n
  vlAddr := oePtr + m + n + n
  elAddr := vlAddr + n'
  boAddr := elAddr + m'
  beAddr := boAddr + dLen + 1
  teAddr := beAddr + dLen
  oG := teAddr + dLen + 3
  bG := oG + n' + 1
  eG := bG + m' + m'
  ctx := eG + m' + m'
  ign := pack5P(ctx, b, n', m', eAddr, vlAddr)
  ign := pack5P(ctx + 5, elAddr, kBags, boAddr, beAddr, teAddr)
  ign := pack5P(ctx + 10, oG, bG, eG, ovPtr, oePtr)
  return ctx
}

/-- Named pure-`ℕ` input for `rocQueryPackCtxSpec`. -/
structure RocQueryPackCtxInput where
  b : ℕ
  n : ℕ
  m : ℕ
  n' : ℕ
  m' : ℕ
  kBags : ℕ
  dLen : ℕ
  cur : ℕ

/-- Specification of `rocQueryPackCtx`. -/
def rocQueryPackCtxSpec (w : ℕ) : Spec RocQueryPackCtxInput where
  pre := fun inp args =>
    let pCtx := rocCtxAddr inp.n inp.m inp.n' inp.m' inp.dLen inp.cur
    ⌜args = [inp.b, inp.n, inp.m, inp.n', inp.m', inp.kBags, inp.dLen, inp.cur] ∧
      inp.b < 2 ^ w ∧
      inp.kBags ≤ inp.dLen ∧
      pCtx + 15 < 2 ^ w⌝ *
    Assn.free pCtx 15 *
    $ (260 : ℤ)
  post := fun inp args v =>
    let pCtx := rocCtxAddr inp.n inp.m inp.n' inp.m' inp.dLen inp.cur
    ⌜args = [inp.b, inp.n, inp.m, inp.n', inp.m', inp.kBags, inp.dLen, inp.cur] ∧
      v = pCtx⌝ *
    Assn.list pCtx (rocCtxFields inp.b inp.n inp.m inp.n' inp.m' inp.kBags inp.dLen inp.cur)

theorem rocQueryPackCtx_meets {w : ℕ} {p : Program} {f pack5P : ℕ}
    (hproc : p.procs[f]? = some (rocQueryPackCtx pack5P))
    (hpack5 : Meets w p pack5P (rocQueryPack5Spec w)) :
    Meets w p f (rocQueryPackCtxSpec w) := by
  sep_enter ⟨b, n, m, n', m', kBags, dLen, cur⟩ with hbW hkLe hctxW
  wr_set pCtx := rocCtxAddr n m n' m' dLen cur
  have hctxW' : cur + 4 * n + 3 * m + 2 * n' + 5 * m' + 3 * dLen + 22 < 2 ^ w := by
    dsimp only [pCtx, rocCtxAddr] at hctxW; wr_omega
  have hfree3 : Assn.free pCtx 15 =
      Assn.free pCtx 5 * Assn.free (pCtx + 5) 5 * Assn.free (pCtx + 10) 5 := by
    rw [show (15 : ℕ) = 5 + (5 + 5) from rfl, Assn.free_add', Assn.free_add',
      show pCtx + 5 + 5 = pCtx + 10 by wr_omega, mul_assoc]
  sep_apply hfree3
  sep_step -- eAddr
  sep_step -- ovPtr
  sep_step -- oePtr
  sep_step -- vlAddr
  sep_step -- elAddr
  sep_step -- boAddr
  sep_step -- beAddr
  sep_step -- teAddr
  sep_step -- oG
  sep_step -- bG
  sep_step -- eG
  sep_step -- ctx
  have hctx_eq : ctx = pCtx := by dsimp only [pCtx, rocCtxAddr]; wr_omega
  rw [hctx_eq] at *
  wr_set vE := cur + n + 2
  wr_set vOv := vE + m + m
  wr_set vOe := vOv + n
  wr_set vVl := vOe + m + n + n
  wr_set vEl := vVl + n'
  wr_set vBo := vEl + m'
  wr_set vBe := vBo + dLen + 1
  wr_set vTe := vBe + dLen
  wr_set vOG := vTe + dLen + 3
  wr_set vBG := vOG + n' + 1
  wr_set vEG := vBG + m' + m'
  sep_step from (pCtx, b, n', m', vE, vVl) -- pack5P 1
  sep_step from (pCtx + 5, vEl, kBags, vBo, vBe, vTe) -- pack5P 2
  sep_step from (pCtx + 10, vOG, vBG, vEG, vOv, vOe) -- pack5P 3
  have hjoin : Assn.list pCtx [b, n', m', vE, vVl] *
      Assn.list (pCtx + 5) [vEl, kBags, vBo, vBe, vTe] *
      Assn.list (pCtx + 10) [vOG, vBG, vEG, vOv, vOe] =
      Assn.list pCtx (rocCtxFields b n m n' m' kBags dLen cur) := by
    rw [show pCtx + 5 = pCtx + [b, n', m', vE, vVl].length from rfl,
      ← Assn.list_append,
      show pCtx + 10 = pCtx + ([b, n', m', vE, vVl] ++ [vEl, kBags, vBo, vBe, vTe]).length from rfl,
      ← Assn.list_append]
    rfl
  sep_apply hjoin
  sep_step -- return ctx

/-! ## Section 2: Build induced graph, `nid`, and vertex labels (`rocQueryBuildInduced`) -/

/-- Scratch blocks produced by `rocQueryBuildInduced` (the `markU` block and the four
padding blocks inside `Wram.subGraphAssn`). -/
def rocIndScratchAssn (cur pG' : ℕ) (J G' : Graph) (origV origE : List ℕ) : Assn :=
  Assn.block cur J.n *
  Assn.block (pG' + 1 + 1 + (G'.m + G'.m)) (J.m + J.m - (G'.m + G'.m)) *
  Assn.block (pG' + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
  Assn.block (pG' + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
  Assn.block (pG' + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n

/-- Space consumed by `rocQueryBuildInduced`: `markU`, `subGraph`, `nid`, and `vLabel`. -/
def rocIndSp (J G' : Graph) : ℕ :=
  4 * J.n + 3 * J.m + 2 + G'.n

/-- Build `G' = inducedSubgraph J U`, the `nid` inverse map, and `vLabel` for `S`, returning
`nidPtr = cur + J.n + (2 + 2 * J.n + 3 * J.m)`. -/
wram_def rocQueryBuildInduced (markValP inducedP buildNidP buildVlP : ℕ)
    (jPtr, uArr, uLen, sPtr, a, cur) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  markU := cur
  ign := markValP(uArr, uLen, markU, 1)
  g' := markU + n
  nidPtr := inducedP(jPtr, markU, g')
  n' := mem[g']
  ovPtr := g' + 2 + m + m
  ign := buildNidP(ovPtr, n', nidPtr)
  vlAddr := nidPtr + n
  ign := buildVlP(sPtr, a, nidPtr, vlAddr)
  return nidPtr
}

/-- Named input for `rocQueryBuildInducedSpec`. -/
structure RocQueryBuildIndInput where
  J : Graph
  S : List ℕ
  U : List ℕ
  jPtr : ℕ
  uArr : ℕ
  sPtr : ℕ
  cur : ℕ

/-- Specification of `rocQueryBuildInduced`. -/
def rocQueryBuildInducedSpec (w : ℕ) : Spec RocQueryBuildIndInput where
  pre := fun inp args =>
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let spInd := rocIndSp inp.J G'
    let cost := Wram.inducedSubgraphCost inp.J.n inp.J.m + 25 * inp.U.length +
      25 * G'.n + 30 * inp.S.length + (2 + 2 * inp.J.n + 3 * inp.J.m) + 180
    ⌜args = [inp.jPtr, inp.uArr, inp.U.length, inp.sPtr, inp.S.length, inp.cur] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.uArr + inp.U.length < 2 ^ w ∧
      inp.sPtr + inp.S.length < 2 ^ w ∧
      inp.cur + spInd < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.uArr inp.U *
    Assn.list inp.sPtr inp.S *
    Assn.free inp.cur spInd *
    $ (cost : ℤ)
  post := fun inp args v =>
    ⨆ (nid1 : List ℕ),
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let L := labelledInduced inp.J inp.U.toFinset inp.S
    let origV := inducedOrigV inp.J inp.U.toFinset
    let origE := Wram.subOrigE inp.J (fun e => decide (e.1 ∈ inp.U.toFinset ∧ e.2 ∈ inp.U.toFinset))
    let pG' := inp.cur + inp.J.n
    let pNid := pG' + (2 + 2 * inp.J.n + 3 * inp.J.m)
    let pVl := pNid + inp.J.n
    ⌜args = [inp.jPtr, inp.uArr, inp.U.length, inp.sPtr, inp.S.length, inp.cur] ∧
      v = pNid ∧
      nid1.length = inp.J.n ∧
      (∀ u < inp.J.n, u ∈ inp.U.toFinset → nid1.getD u 0 = inducedNewId inp.U.toFinset u)⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.uArr inp.U *
    Assn.list inp.sPtr inp.S *
    rocIndScratchAssn inp.cur pG' inp.J G' origV origE *
    Assn.list pG' G'.encode *
    Assn.list (pG' + 1 + 1 + (inp.J.m + inp.J.m)) origV *
    Assn.list (pG' + 1 + 1 + (inp.J.m + inp.J.m) + inp.J.n) origE *
    Assn.list pNid nid1 *
    Assn.list pVl L.vLabel

theorem rocQueryBuildInduced_meets {w : ℕ} {p : Program}
    {f markValP inducedP buildNidP buildVlP : ℕ}
    (hproc : p.procs[f]? = some (rocQueryBuildInduced markValP inducedP buildNidP buildVlP))
    (hmark : Meets w p markValP ((rocMarkValSpec w).withCost fun x _ => 25 * x.1.length + 15))
    (hinduced : 1 < 2 ^ w → Meets w p inducedP ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m))
    (hnid : Meets w p buildNidP ((rocBuildNewIdSpec w).withCost fun x _ => 25 * (inducedOrigV x.1 x.2).length + 15))
    (hvl : Meets w p buildVlP ((rocBuildVLabelSpec w).withCost fun x _ => 30 * x.2.2.1.length + 15)) :
    Meets w p f (rocQueryBuildInducedSpec w) := by
  sep_enter ⟨J, S, U, jPtr, uArr, sPtr, cur⟩
    with hJ hSnd hUnd hUlt hSU hjW huW hsW hcurW hw1
  wr_set G' := inducedSubgraph J U.toFinset
  wr_set origV := inducedOrigV J U.toFinset
  wr_set origE := Wram.subOrigE J (fun e => decide (e.1 ∈ U.toFinset ∧ e.2 ∈ U.toFinset))
  wr_set pG' := cur + J.n
  wr_set pNid := pG' + (2 + 2 * J.n + 3 * J.m)
  wr_set pVl := pNid + J.n
  have hinduced' := hinduced hw1
  have hU_sub : U.toFinset ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hUlt v (List.mem_toFinset.mp hv))
  have hG'n_le : G'.n ≤ J.n := Wram.subOrigV_length_le J.n _
  have hSlen_le : S.length ≤ J.n := by
    have h1 : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hSnd).symm
    have h2 : S.toFinset.card ≤ (Finset.range J.n).card := Finset.card_le_card (hSU.trans hU_sub)
    simpa using h1.trans_le h2
  have hcurW' : cur + (4 * J.n + 3 * J.m + 2 + G'.n) < 2 ^ w := by
    simpa [rocIndSp] using hcurW
  have hfree_split : Assn.free cur (rocIndSp J G') =
      Assn.list cur (List.replicate J.n 0) *
      Assn.free pG' (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) *
      Assn.list pNid (List.replicate J.n 0) *
      Assn.list pVl (List.replicate G'.n 0) := by
    have hsum : rocIndSp J G' = J.n + ((1 + 1 + (J.m + J.m) + J.n + J.m + J.n) + (J.n + G'.n)) := by
      unfold rocIndSp; wr_omega
    rw [hsum]; simp only [mul_assoc]
    refine free_split_step pG' rfl ?_
    refine free_split_step pNid (by dsimp only [pNid, pG']; wr_omega) ?_
    refine free_split_step pVl rfl rfl
  have hJ_split : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 1 + 1) (WordRAM.Std.edgeCells J.edges) :=
    Wram.list_encode_eq jPtr J
  sep_apply hfree_split
  sep_apply hJ_split
  sep_step -- n := mem[jPtr]
  sep_step -- m := mem[jPtr + 1]
  sep_apply hJ_split.symm
  sep_step -- markU := cur
  sep_step from (U, List.replicate J.n 0, 1) with hdst_len hdst_get -- markValP
  have hdst_len' : dst1.length = J.n := by simpa using hdst_len
  have hmark_eq := inducedGraph_eq_inducedSubgraph hUlt hdst_len' (fun v hv => by
    have h1 := hdst_get v (by simpa using hv)
    rw [List.getD_eq_getElem (List.replicate J.n 0) 0 (by simp [hv]), List.getElem_replicate] at h1
    exact h1)
  sep_step -- g' := markU + n
  have hg'_eq : g' = pG' := hg'
  rw [hg'_eq] at *
  have hj2 : jPtr + 1 + 1 < 2 ^ w := by
    have : 2 ≤ J.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply (roc_free_eq_tank_mul_debt pG' (1 + 1 + (J.m + J.m) + J.n + J.m + J.n))
  sep_step from (J, dst1, 0) -- inducedP
  have hnidPtr_eq : nidPtr = pNid := by dsimp only [pNid, pG'] at *; wr_omega
  rw [hnidPtr_eq] at *
  sep_apply (list_le_block_of_len hdst_len')
  rw [hmark_eq.1, hmark_eq.2.1, hmark_eq.2.2]
  unfold Wram.subGraphAssn
  have hscr : Assn.block cur J.n *
      Assn.block (pG' + 1 + 1 + (G'.m + G'.m)) (J.m + J.m - (G'.m + G'.m)) *
      Assn.block (pG' + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
      Assn.block (pG' + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
      Assn.block (pG' + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n =
      rocIndScratchAssn cur pG' J G' origV origE := rfl
  sep_apply hscr
  have hG'_split : Assn.list pG' G'.encode =
      (pG' ↦ G'.n) * ((pG' + 1) ↦ G'.m) * Assn.list (pG' + 1 + 1) (WordRAM.Std.edgeCells G'.edges) :=
    Wram.list_encode_eq pG' G'
  sep_apply hG'_split
  sep_step -- n' := mem[g']
  sep_apply hG'_split.symm
  sep_step -- ovPtr := g' + 2 + m + m
  have hov_eq : ovPtr = pG' + 1 + 1 + (J.m + J.m) := by wr_omega
  rw [hov_eq] at *
  sep_step from (J, U.toFinset) with hnid_len hnid_get -- buildNidP
  sep_step -- vlAddr := nidPtr + n
  have hvl_eq : vlAddr = pVl := by dsimp only [pVl, pNid, pG'] at *; wr_omega
  rw [hvl_eq] at *
  sep_step from (J, U.toFinset, S, nid1) -- buildVlP
  sep_step -- return nidPtr

/-! ## Section 3: Unpack mapped TD and build incidence arrays (`rocQueryBuildTdInc`) -/

/-- Space consumed by `rocQueryBuildTdInc`: `eLabel`, `bo`, `be`, `te`, `tdMeta`, and `inc`. -/
def rocTdIncSp (G' : Graph) (dLen : ℕ) : ℕ :=
  G'.n + 5 * G'.m + 3 * dLen + 5

/-- Scratch blocks produced by `rocQueryBuildTdInc`: retired `nid`, TD buffer tails, and
retired `tdMeta`. -/
def rocTdScratchAssn (pNid pBo pBe pTe pMeta : ℕ) (n dLen : ℕ) (D' : TreeDecomp) : Assn :=
  Assn.block pNid n *
  Assn.free (pBo + (D'.k + 1)) (dLen + 1 - (D'.k + 1)) *
  Assn.free (pBe + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D') *
  Assn.free (pTe + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length) *
  Assn.block pMeta 3

/-- Unpack mapped tree decomposition `D'` and build incidence arrays of `G'`, returning `D'.k`. -/
wram_def rocQueryBuildTdInc (unpackTdP incBuildP : ℕ)
    (n, m, dPtr, dLen, cur) {
  g' := cur + n
  n' := mem[g']
  m' := mem[g' + 1]
  nidPtr := g' + 2 + n + n + m + m + m
  boAddr := nidPtr + n + n' + m'
  beAddr := boAddr + dLen + 1
  teAddr := beAddr + dLen
  tdMeta := teAddr + dLen
  ign := unpackTdP(dPtr, nidPtr, boAddr, beAddr, teAddr, tdMeta)
  kBags := mem[tdMeta]
  incPtr := tdMeta + 3
  ign := incBuildP(g', incPtr)
  return kBags
}

/-- Named input for `rocQueryBuildTdIncSpec`. -/
structure RocQueryBuildTdIncInput where
  J : Graph
  S : List ℕ
  U : List ℕ
  D : TreeDecomp
  nid1 : List ℕ
  dPtr : ℕ
  cur : ℕ

/-- Specification of `rocQueryBuildTdInc`. -/
def rocQueryBuildTdIncSpec (w : ℕ) : Spec RocQueryBuildTdIncInput where
  pre := fun inp args =>
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let L := labelledInduced inp.J inp.U.toFinset inp.S
    let dLen := inp.D.encode.length
    let pG' := inp.cur + inp.J.n
    let pNid := pG' + (2 + 2 * inp.J.n + 3 * inp.J.m)
    let pVl := pNid + inp.J.n
    let pEl := pVl + G'.n
    let spTd := rocTdIncSp G' dLen
    let cost := 80 * dLen + 120 + Wram.incBuildCost G'.n G'.m +
      (G'.n + 1 + 4 * G'.m) + 180
    ⌜args = [inp.J.n, inp.J.m, inp.dPtr, dLen, inp.cur] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.D.IsInducedTreeDecomp inp.J inp.U.toFinset ∧
      inp.nid1.length = inp.J.n ∧
      (∀ u < inp.J.n, u ∈ inp.U.toFinset → inp.nid1.getD u 0 = inducedNewId inp.U.toFinset u) ∧
      inp.dPtr + dLen < 2 ^ w ∧
      pEl + spTd < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.dPtr inp.D.encode *
    Assn.list pG' G'.encode *
    Assn.list pNid inp.nid1 *
    Assn.list pVl L.vLabel *
    Assn.free pEl spTd *
    $ (cost : ℤ)
  post := fun inp args v =>
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let D' := renumberInducedTD inp.U.toFinset inp.D
    let L := labelledInduced inp.J inp.U.toFinset inp.S
    let dLen := inp.D.encode.length
    let pG' := inp.cur + inp.J.n
    let pNid := pG' + (2 + 2 * inp.J.n + 3 * inp.J.m)
    let pVl := pNid + inp.J.n
    let pEl := pVl + G'.n
    let pBo := pEl + G'.m
    let pBe := pBo + (dLen + 1)
    let pTe := pBe + dLen
    let pMeta := pTe + dLen
    let pInc := pMeta + 3
    ⌜args = [inp.J.n, inp.J.m, inp.dPtr, dLen, inp.cur] ∧
      v = D'.k⌝ *
    Assn.list inp.dPtr inp.D.encode *
    (pG' ↦ G'.n) * ((pG' + 1) ↦ G'.m) *
    rocTdScratchAssn pNid pBo pBe pTe pMeta inp.J.n dLen D' *
    Mso.bagQueryInputAssn (pG' + 2) pVl pEl pBo pBe pTe L D' *
    Wram.incAssn pInc (pInc + G'.n + 1) (pInc + G'.n + 1 + (G'.m + G'.m)) G'

theorem rocQueryBuildTdInc_meets {w : ℕ} {p : Program}
    {f unpackTdP incBuildP : ℕ}
    (hproc : p.procs[f]? = some (rocQueryBuildTdInc unpackTdP incBuildP))
    (htd : Meets w p unpackTdP ((rocUnpackMappedTDSpec w).withCost fun x _ => 80 * x.2.2.1.encode.length + 120))
    (hinc : 1 < 2 ^ w → Meets w p incBuildP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m)) :
    Meets w p f (rocQueryBuildTdIncSpec w) := by
  sep_enter ⟨J, S, U, D, nid1, dPtr, cur⟩
    with hJ hSnd hUnd hUlt hSU hD hnid_len hnid_get hdW hspW hw1
  wr_set G' := inducedSubgraph J U.toFinset
  wr_set D' := renumberInducedTD U.toFinset D
  wr_set L := labelledInduced J U.toFinset S
  wr_set dLen := D.encode.length
  wr_set pG' := cur + J.n
  wr_set pNid := pG' + (2 + 2 * J.n + 3 * J.m)
  wr_set pVl := pNid + J.n
  wr_set pEl := pVl + G'.n
  wr_set pBo := pEl + G'.m
  wr_set pBe := pBo + (dLen + 1)
  wr_set pTe := pBe + dLen
  wr_set pMeta := pTe + dLen
  wr_set pInc := pMeta + 3
  have hinc' := hinc hw1
  have hU_sub : U.toFinset ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hUlt v (List.mem_toFinset.mp hv))
  have hG'val : G'.IsValid := inducedSubgraph_isValid hJ U.toFinset
  have hD_enc_len := td_encode_length_eq D
  unfold Mso.decompSize at hD_enc_len
  have hD'k : D'.k = D.k := renumberInducedTD_k U.toFinset D
  have hD'tot : Mso.bagTotalSize D' = Mso.bagTotalSize D := renumberInducedTD_bagTotalSize U.toFinset D
  have hD'te : D'.treeEdges = D.treeEdges := rfl
  have hD'te_len : D'.treeEdges.length = D.treeEdges.length := congrArg List.length hD'te
  have hspW' : pEl + (G'.n + 5 * G'.m + 3 * dLen + 5) < 2 ^ w := by
    simpa [rocTdIncSp] using hspW
  have hfree_split : Assn.free pEl (rocTdIncSp G' dLen) =
      Assn.list pEl (List.replicate G'.m 0) *
      Assn.free pBo (dLen + 1) *
      Assn.free pBe dLen *
      Assn.free pTe dLen *
      Assn.free pMeta 3 *
      Assn.free pInc (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)) := by
    have hsum : rocTdIncSp G' dLen =
        G'.m + ((dLen + 1) + (dLen + (dLen + (3 + (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)))))) := by
      unfold rocTdIncSp; wr_omega
    rw [hsum]; simp only [mul_assoc]
    refine free_split_step pBo rfl ?_
    refine free_split_step pBe rfl ?_
    refine free_split_step pTe rfl ?_
    refine free_split_step pMeta rfl ?_
    refine free_split_step pInc rfl rfl
  have hG'_split : Assn.list pG' G'.encode =
      (pG' ↦ G'.n) * ((pG' + 1) ↦ G'.m) * Assn.list (pG' + 1 + 1) (WordRAM.Std.edgeCells G'.edges) :=
    Wram.list_encode_eq pG' G'
  sep_apply hfree_split
  sep_step -- g' := cur + n
  have hg'_eq : g' = pG' := hg'
  rw [hg'_eq] at *
  sep_apply hG'_split
  sep_step -- n' := mem[g']
  sep_step -- m' := mem[g' + 1]
  sep_apply hG'_split.symm
  sep_step -- nidPtr
  have hnidPtr_eq : nidPtr = pNid := by dsimp only [pNid, pG'] at *; wr_omega
  rw [hnidPtr_eq] at *
  sep_step -- boAddr
  have hbo_eq : boAddr = pBo := by dsimp only [pBo, pEl, pVl, pNid, pG'] at *; wr_omega
  rw [hbo_eq] at *
  sep_step -- beAddr
  have hbe_eq : beAddr = pBe := by dsimp only [pBe, pBo, dLen] at *; wr_omega
  rw [hbe_eq] at *
  sep_step -- teAddr
  sep_step -- tdMeta
  have hmeta_eq : tdMeta = pMeta := by dsimp only [pMeta, pTe, pBe, dLen] at *; wr_omega
  rw [hmeta_eq] at *
  sep_step from (J, U.toFinset, D, nid1, dLen + 1, dLen, dLen) -- unpackTdP
  sep_apply (list_le_block_of_len hnid_len)
  sep_step -- kBags := mem[tdMeta]
  try simp only [List.getElem_cons_zero] at hkBags
  sep_apply (list_le_block_of_len (show [D'.k, Mso.bagTotalSize D', D'.treeEdges.length].length = 3 from rfl))
  sep_step -- incPtr := tdMeta + 3
  sep_apply (roc_free_eq_tank_mul_debt pInc (G'.n + 1 + (G'.m + G'.m) + (G'.m + G'.m)))
  sep_step from (G', 0) -- incBuildP
  sep_apply hG'_split
  have htd_scr : Assn.block pNid J.n *
      Assn.free (pBo + (D'.k + 1)) (dLen + 1 - (D'.k + 1)) *
      Assn.free (pBe + Mso.bagTotalSize D') (dLen - Mso.bagTotalSize D') *
      Assn.free (pTe + 2 * D'.treeEdges.length) (dLen - 2 * D'.treeEdges.length) *
      Assn.block pMeta 3 =
      rocTdScratchAssn pNid pBo pBe pTe pMeta J.n dLen D' := rfl
  have hbq_fold : Assn.list (pG' + 1 + 1) (WordRAM.Std.edgeCells G'.edges) *
      Assn.list pVl L.vLabel *
      Assn.list pEl (List.replicate G'.m 0) *
      Assn.list pBo (Mso.bagOffsets D') *
      Assn.list pBe D'.bags.flatten *
      Assn.list pTe (WordRAM.Std.edgeCells D'.treeEdges) =
      Mso.bagQueryInputAssn (pG' + 2) pVl pEl pBo pBe pTe L D' := rfl
  sep_apply htd_scr
  sep_apply hbq_fold
  sep_step -- return kBags

/-! ## Section 4: Full context builder (`rocQueryBuildCtx`) -/

/-- Build the induced graph `G' = inducedSubgraph J U`, vertex/edge labels, mapped TD `D'`,
incidence arrays of `G'`, and the 15-word `ctx` array at `cur + rocPreSp - 15`, returning `ctx`. -/
wram_def rocQueryBuildCtx (buildIndP buildTdIncP packCtxP : ℕ)
    (b, jPtr, sPtr, a, udPtr, udLen, cur) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  uLen := mem[udPtr]
  uArr := udPtr + 1
  dPtr := uArr + uLen
  dLen := udLen - (1 + uLen)
  ign := buildIndP(jPtr, uArr, uLen, sPtr, a, cur)
  kBags := buildTdIncP(n, m, dPtr, dLen, cur)
  g' := cur + n
  n' := mem[g']
  m' := mem[g' + 1]
  ctx := packCtxP(b, n, m, n', m', kBags, dLen, cur)
  return ctx
}

/-- Named input for `rocQueryBuildCtxSpec`. -/
structure RocQueryBuildCtxInput where
  b : ℕ
  d' : ℕ
  J : Graph
  S : List ℕ
  U : List ℕ
  D : TreeDecomp

/-- Specification of `rocQueryBuildCtx`. -/
def rocQueryBuildCtxSpec (w : ℕ) : Spec RocQueryBuildCtxInput where
  pre := fun inp args =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (cur : ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let sp := rocPreSp inp.J G' inp.D.encode.length
    let cost := 400 * (inp.J.size + ud.length + 1) + 30 * inp.S.length + 700
    ⌜args = [inp.b, jPtr, sPtr, inp.S.length, udPtr, ud.length, cur] ∧
      inp.J.IsValid ∧ inp.S.Nodup ∧ inp.U.Nodup ∧
      (∀ v ∈ inp.U, v < inp.J.n) ∧ inp.S.toFinset ⊆ inp.U.toFinset ∧
      inp.D.IsInducedTreeDecomp inp.J inp.U.toFinset ∧
      inp.D.WidthAtMost inp.b ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      sPtr + inp.S.length < 2 ^ w ∧
      udPtr + ud.length < 2 ^ w ∧
      inp.b < 2 ^ w ∧
      cur + sp < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    Assn.free cur sp *
    $ (cost : ℤ)
  post := fun inp args v =>
    ⨆ (jPtr : ℕ) (sPtr : ℕ) (udPtr : ℕ) (cur : ℕ),
    let ud := encList inp.U ++ inp.D.encode
    let G' := inducedSubgraph inp.J inp.U.toFinset
    let sp := rocPreSp inp.J G' inp.D.encode.length
    let c := rocQueryCtxOf inp.J inp.U.toFinset inp.S inp.D inp.b inp.S.length inp.d' cur
    ⌜args = [inp.b, jPtr, sPtr, inp.S.length, udPtr, ud.length, cur] ∧
      v = cur + sp - 15 ∧
      rocQueryCtxValid w c⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list sPtr inp.S *
    Assn.list udPtr ud *
    rocQueryCtxAssn c v *
    rocQueryScratchAssn c cur

theorem rocQueryBuildCtx_meets {w : ℕ} {p : Program}
    {f buildIndP buildTdIncP packCtxP : ℕ}
    (hproc : p.procs[f]? = some (rocQueryBuildCtx buildIndP buildTdIncP packCtxP))
    (hbuildInd : Meets w p buildIndP (rocQueryBuildInducedSpec w))
    (hbuildTdInc : Meets w p buildTdIncP (rocQueryBuildTdIncSpec w))
    (hpackCtx : Meets w p packCtxP (rocQueryPackCtxSpec w)) :
    Meets w p f (rocQueryBuildCtxSpec w) := by
  sep_enter ⟨b, d', J, S, U, D⟩
    with hJ hSnd hUnd hUlt hSU hD hDw hjW hsW hudW hbW hcurW hw1
  wr_set ud := encList U ++ D.encode
  wr_set G' := inducedSubgraph J U.toFinset
  wr_set D' := renumberInducedTD U.toFinset D
  wr_set L := labelledInduced J U.toFinset S
  wr_set origV := inducedOrigV J U.toFinset
  wr_set origE := Wram.subOrigE J (fun e => decide (e.1 ∈ U.toFinset ∧ e.2 ∈ U.toFinset))
  wr_set dLen := D.encode.length
  wr_set sp := rocPreSp J G' dLen
  wr_set c := rocQueryCtxOf J U.toFinset S D b S.length d' cur
  have hU_sub : U.toFinset ⊆ Finset.range J.n := fun v hv =>
    Finset.mem_range.mpr (hUlt v (List.mem_toFinset.mp hv))
  have hG'n_le : G'.n ≤ J.n := Wram.subOrigV_length_le J.n _
  have hSlen_le : S.length ≤ J.n := by
    have h1 : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hSnd).symm
    have h2 : S.toFinset.card ≤ (Finset.range J.n).card := Finset.card_le_card (hSU.trans hU_sub)
    simpa using h1.trans_le h2
  have hG'm_le : G'.m ≤ J.m := by
    rw [show G'.m = origE.length from Wram.subGraph_m J _ _]
    exact Wram.subOrigE_length_le J _
  have hud_len : ud.length = 1 + U.length + dLen := by
    unfold ud encList; simp [List.length_append, dLen]; wr_omega
  have hD_enc_len := td_encode_length_eq D
  unfold Mso.decompSize at hD_enc_len
  have hD'k : D'.k = D.k := renumberInducedTD_k U.toFinset D
  have hD'tot : Mso.bagTotalSize D' = Mso.bagTotalSize D := renumberInducedTD_bagTotalSize U.toFinset D
  have hD'te : D'.treeEdges = D.treeEdges := rfl
  have hD'te_len : D'.treeEdges.length = D.treeEdges.length := congrArg List.length hD'te
  wr_set pG' := cur + J.n
  wr_set pNid := pG' + (2 + 2 * J.n + 3 * J.m)
  wr_set pVl := pNid + J.n
  wr_set pEl := pVl + G'.n
  wr_set pBo := pEl + G'.m
  wr_set pBe := pBo + (dLen + 1)
  wr_set pTe := pBe + dLen
  wr_set pMeta := pTe + dLen
  wr_set pInc := pMeta + 3
  wr_set pCtx := cur + sp - 15
  have hJ_split : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 1 + 1) (WordRAM.Std.edgeCells J.edges) :=
    Wram.list_encode_eq jPtr J
  have hud_split : Assn.list udPtr ud =
      (udPtr ↦ U.length) * Assn.list (udPtr + 1) U * Assn.list (udPtr + 1 + U.length) D.encode := by
    unfold ud encList; rw [List.cons_append, Assn.list_cons, Assn.list_append, mul_assoc]
  have hfree3 : Assn.free cur sp =
      Assn.free cur (rocIndSp J G') *
      Assn.free pEl (rocTdIncSp G' dLen) *
      Assn.free pCtx 15 := by
    have hsum : sp = rocIndSp J G' + (rocTdIncSp G' dLen + 15) := by
      dsimp only [sp, rocPreSp, rocIndSp, rocTdIncSp]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add', mul_assoc]
    have h1 : cur + rocIndSp J G' = pEl := by
      dsimp only [pEl, pVl, pNid, pG', rocIndSp]; wr_omega
    have h2 : pEl + rocTdIncSp G' dLen = pCtx := by
      dsimp only [pCtx, sp, rocPreSp, pEl, pVl, pNid, pG', rocTdIncSp]; wr_omega
    rw [h1, h2]
  sep_apply hJ_split
  sep_apply hud_split
  sep_apply hfree3
  sep_step -- n := mem[jPtr]
  sep_step -- m := mem[jPtr + 1]
  sep_step -- uLen := mem[udPtr]
  sep_step -- uArr := udPtr + 1
  sep_step -- dPtr := uArr + uLen
  sep_step -- dLen := udLen - (1 + uLen)
  have hdLen_eq : ud.length - (1 + U.length) = dLen := by wr_omega
  rw [hdLen_eq] at hdLen_1
  sep_apply hJ_split.symm
  -- Step 1: Call `buildIndP`
  have hcurIndW : cur + rocIndSp J G' < 2 ^ w := by
    dsimp only [sp, rocPreSp, rocIndSp] at hcurW ⊢; wr_omega
  have hpElTdW : pEl + rocTdIncSp G' dLen < 2 ^ w := by
    dsimp only [pEl, pVl, pNid, pG', sp, rocPreSp, rocTdIncSp] at hcurW ⊢; wr_omega
  have hD'k_le : D'.k ≤ dLen := by wr_omega
  sep_step from (⟨J, S, U, jPtr, udPtr + 1, sPtr, cur⟩ : RocQueryBuildIndInput)
    with hnid_len hnid_get
  -- Step 2: Call `buildTdIncP`
  sep_step from (⟨J, S, U, D, nid1, udPtr + 1 + U.length, cur⟩ : RocQueryBuildTdIncInput)
  -- Step 3: Read `n'`, `m'` from `pG'`, `pG' + 1`, then call `packCtxP`
  sep_step -- g' := cur + n
  have hg'_eq : g' = pG' := hg'
  rw [hg'_eq] at *
  sep_step -- n' := mem[g']
  sep_step -- m' := mem[g' + 1]
  have hpCtx_addr : rocCtxAddr J.n J.m G'.n G'.m dLen cur = pCtx := rocCtxAddr_eq_sub J G' dLen cur
  have hpCtx_addr_w : rocCtxAddr J.n J.m G'.n G'.m dLen cur + 15 < 2 ^ w := by
    rw [hpCtx_addr]; dsimp only [pCtx, sp, rocPreSp] at hcurW ⊢; wr_omega
  sep_apply (congrArg (fun a => Assn.free a 15) hpCtx_addr.symm)
  sep_step from (⟨b, J.n, J.m, G'.n, G'.m, D'.k, dLen, cur⟩ : RocQueryPackCtxInput)
  have hctx_eq : ctx = pCtx := hctx.trans hpCtx_addr
  rw [hctx_eq] at *
  sep_apply (congrArg (fun a => Assn.list a _) hpCtx_addr)
  sep_apply (congrArg (Assn.list pCtx) (rocCtxFields_eq_rocCtxWords J U.toFinset S D b S.length d' cur))
  -- Step 4: Fold `hud_split`, `rocQueryScratchAssn`, `rocQueryCtxBody`, and `rocQueryCtxAssn`
  sep_apply hud_split.symm
  have hscr_fold : rocIndScratchAssn cur pG' J G' origV origE *
      (pG' ↦ G'.n) * ((pG' + 1) ↦ G'.m) *
      rocTdScratchAssn pNid pBo pBe pTe pMeta J.n dLen D' =
      rocQueryScratchAssn c cur := by
    unfold rocIndScratchAssn rocTdScratchAssn rocQueryScratchAssn rocSubGraphPadAssn
    dsimp only [c, rocQueryCtxOf, pG', pNid, pBo, pBe, pTe, pMeta, pEl, pVl, G', D', origV, origE, dLen]
    ac_rfl
  have hbody_fold : Mso.bagQueryInputAssn (pG' + 2) pVl pEl pBo pBe pTe L D' *
      Wram.incAssn pInc (pInc + G'.n + 1) (pInc + G'.n + 1 + (G'.m + G'.m)) G' *
      Assn.list (pG' + 1 + 1 + (J.m + J.m)) origV *
      Assn.list (pG' + 1 + 1 + (J.m + J.m) + J.n) origE =
      rocQueryCtxBody c := by
    unfold rocQueryCtxBody
    dsimp only [c, rocQueryCtxOf, pInc, pMeta, pTe, pBe, pBo, pEl, pVl, pNid, pG', L, D', G', origV, origE, dLen]
    rfl
  sep_apply hscr_fold
  sep_apply hbody_fold
  sep_apply (rocQueryCtxAssn_eq_list_mul_body c pCtx).symm
  have hctxV : rocQueryCtxValid w c := by
    refine ⟨hJ, hU_sub, hSnd, hSU, rfl, hD, hDw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (dsimp only [c, rocQueryCtxOf, sp, rocPreSp, dLen, G', D'] at hcurW hG'n_le hG'm_le hD'k hD'tot hD'te_len ⊢; wr_omega)
  sep_step -- return ctx
  dsimp only [Wram.inducedSubgraphCost, Wram.incBuildCost, Graph.size, G'] at *
  push_cast; wr_omega

end MinorDecomp
