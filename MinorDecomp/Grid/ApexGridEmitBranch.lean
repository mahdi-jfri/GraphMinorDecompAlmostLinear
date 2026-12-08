module

public import MinorDecomp.Grid.ApexGridEmitSeg
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b emission procedures for `[KPS, Lemma 5.7]`

This file builds on `MinorDecomp.Grid.ApexGridEmitSeg` to implement and verify `agAppendStarPath`,
`agEmitOneBranch`, `agEmitEdges`, `agEmitTopApex`, and the Phase 2 emission module `agEmitMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ### Procedure 2.5: `agAppendStarPath` -/

/-- Append `if child = n then [] else T₀.pathUp child attV` to `outAddr[pos ..]` and return `pos'`. -/
wram_def agAppendStarPath (attV, child, par, n, outAddr, pos) {
  if child == n {
    return pos
  }
  cur := attV
  done := 0
  while done == 0 {
    mem[outAddr + pos] := cur
    pos := pos + 1
    if cur == child {
      done := 1
    } else {
      cur := mem[par + cur]
    }
  }
  return pos
}

def agAppendStarPathSpec (w : ℕ) :
    Spec (RootedTree × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (T₀, n, attV, child, par, outBase, pref) args =>
    let star := if child = n then [] else T₀.pathUp child attV
    ⨆ (parA : ℕ) (outAddr : ℕ),
    ⌜args = [attV, child, parA, n, outAddr, pref.length] ∧
      T₀.nodes ⊆ Finset.range n ∧ par.length = n ∧
      (∀ v ∈ T₀.nodes, par.getD v 0 = T₀.par v) ∧
      (child = n ∨ (attV ∈ T₀.nodes ∧ child ∈ T₀.nodes ∧ T₀.isAnc child attV)) ∧
      pref.length + star.length ≤ outBase.length ∧
      n + 2 < 2 ^ w ∧ outBase.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list parA par *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (T₀, n, attV, child, par, outBase, pref) args res =>
    let star := if child = n then [] else T₀.pathUp child attV
    ⨆ (parA : ℕ) (outAddr : ℕ),
    ⌜args = [attV, child, parA, n, outAddr, pref.length] ∧
      res = pref.length + star.length⌝ *
      Assn.list parA par *
      Assn.list outAddr ((pref ++ star) ++ outBase.drop (pref.length + star.length))

def agAppendStarPathCost (starLen : ℕ) : ℕ := 45 * starLen + 50

private def AgStarPathLoopInv (T₀ : RootedTree) (child attV : ℕ) (wCur done : ℕ) (em : List ℕ) : Prop :=
  (done = 0 → wCur ∈ T₀.nodes ∧ T₀.isAnc child wCur ∧ em ++ T₀.pathUp child wCur = T₀.pathUp child attV) ∧
  (done = 1 → em = T₀.pathUp child attV) ∧
  (done = 0 ∨ done = 1)

theorem agAppendStarPath_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some agAppendStarPath) :
    Meets w prog f ((agAppendStarPathSpec w).withCost fun x _ =>
      let T₀ := x.1; let n := x.2.1; let attV := x.2.2.1; let child := x.2.2.2.1
      agAppendStarPathCost (if child = n then [] else T₀.pathUp child attV).length) := by
  sep_enter ⟨T₀, n, attV, child, par, outBase, pref⟩ with hTsub hparL hparEq hcase hfit hnW houtW hw1
  sep_step -- if child == n
  · have hch_n : child = n := by wr_omega
    have hst : (if child = n then [] else T₀.pathUp child attV) = [] := by simp [hch_n]
    have hfin_out : pref ++ outBase.drop pref.length =
        (pref ++ (if child = n then [] else T₀.pathUp child attV)) ++
        outBase.drop (pref.length + (if child = n then [] else T₀.pathUp child attV).length) := by
      simp [hst]
    sep_apply (congrArg (Assn.list outAddr) hfin_out)
    sep_step -- return pos
    unfold agAppendStarPathCost; wr_omega
  · have hch_ne : child ≠ n := by wr_omega
    rcases hcase with rfl | ⟨hatt_mem, hch_mem, hanc⟩
    · exact (hch_ne rfl).elim
    have hst : (if child = n then [] else T₀.pathUp child attV) = T₀.pathUp child attV := by simp [hch_ne]
    rw [hst] at hfit
    sep_step; sep_step; sep_step -- skip, cur := attV, done := 0
    have hentry_out : pref ++ outBase.drop pref.length =
        (pref ++ []) ++ outBase.drop (pref ++ []).length := by simp
    sep_apply (congrArg (Assn.list outAddr) hentry_out)
    sep_while
      (fun (st : ℕ × ℕ × List ℕ) =>
        let wCur := st.1; let done := st.2.1; let em := st.2.2
        ⟨[attV, child, parA, n, outAddr, (pref ++ em).length, wCur, done],
         AgStarPathLoopInv T₀ child attV wCur done em,
         45 * (if done = 0 then (T₀.pathUp child wCur).length else 0) + 15,
         [Assn.list parA par,
          Assn.list outAddr ((pref ++ em) ++ outBase.drop (pref ++ em).length)]⟩)
      (fun st => if st.2.1 = 0 then (T₀.pathUp child st.1).length else 0)
      from (attV, 0, [])
      with ⟨wCur, done, em⟩
    · have hdone0 : done = 0 := by wr_omega
      subst done
      obtain ⟨hw_mem, hanc_w, hem_eq⟩ := hinv.1 rfl
      have hlen_add : em.length + (T₀.pathUp child wCur).length = (T₀.pathUp child attV).length := by
        rw [← List.length_append, hem_eq]
      have hposP : 1 ≤ (T₀.pathUp child wCur).length :=
        List.length_pos_of_ne_nil (pathUp_props_full T₀ hw_mem hanc_w).1
      have hfit_cur : (pref ++ em).length < outBase.length := by rw [List.length_append]; wr_omega
      have hout_len : ((pref ++ em) ++ outBase.drop (pref ++ em).length).length = outBase.length := by
        rw [List.length_append, List.length_drop]; wr_omega
      sep_step -- mem[outAddr + pos] := cur
      sep_apply (congrArg (Assn.list outAddr) (ag_list_set_at_prefix_end (base := outBase) (pref := pref ++ em) (val := wCur) hfit_cur))
      sep_step -- pos := pos + 1
      sep_step -- if cur == child
      · have hwc : wCur = child := by wr_omega
        have hsing : T₀.pathUp child wCur = [wCur] := by rw [hwc]; exact pathUp_eq_singleton T₀ child
        have hlen1 : (T₀.pathUp child wCur).length = 1 := by rw [hsing]; rfl
        have hem_done : em ++ [wCur] = T₀.pathUp child attV := by rw [← hsing]; exact hem_eq
        have hout_eq : ((pref ++ em) ++ [wCur]) ++ outBase.drop ((pref ++ em).length + 1) =
            (pref ++ (em ++ [wCur])) ++ outBase.drop (pref ++ (em ++ [wCur])).length := by
          simp [List.append_assoc, Nat.add_assoc]
        sep_apply (congrArg (Assn.list outAddr) hout_eq)
        have hpos_eq : (pref ++ em).length + 1 = (pref ++ (em ++ [wCur])).length := by simp; wr_omega
        sep_run
        exact ⟨fun h => by wr_omega, fun _ => hem_done, Or.inr rfl⟩
      · have hw_ne : wCur ≠ child := by wr_omega
        obtain ⟨_, hp_mem, hanc_p, hcons⟩ := pathUp_eq_cons T₀ hw_mem hanc_w hw_ne
        have hw_lt : wCur < n := Finset.mem_range.mp (hTsub hw_mem)
        have hpar_get : par[wCur]'(by wr_omega) = T₀.par wCur := by
          rw [← hparEq wCur hw_mem, List.getD_eq_getElem _ _ (by wr_omega)]
        have hlen_cons : (T₀.pathUp child wCur).length = (T₀.pathUp child (T₀.par wCur)).length + 1 := by
          rw [hcons, List.length_cons]
        have hem_next : (em ++ [wCur]) ++ T₀.pathUp child (T₀.par wCur) = T₀.pathUp child attV := by
          rw [List.append_assoc, List.singleton_append, ← hcons]; exact hem_eq
        have hout_eq : ((pref ++ em) ++ [wCur]) ++ outBase.drop ((pref ++ em).length + 1) =
            (pref ++ (em ++ [wCur])) ++ outBase.drop (pref ++ (em ++ [wCur])).length := by
          simp [List.append_assoc, Nat.add_assoc]
        sep_apply (congrArg (Assn.list outAddr) hout_eq)
        have hpos_eq : (pref ++ em).length + 1 = (pref ++ (em ++ [wCur])).length := by simp; wr_omega
        sep_run
        · rw [hpar_get]; simp only [↓reduceIte]; wr_omega
        · rw [hpar_get]; simp only [↓reduceIte]; wr_omega
    · have hdone1 : done = 1 := by rcases hinv.2.2 with h0 | h1; wr_omega; exact h1
      have hem_fin : em = T₀.pathUp child attV := hinv.2.1 hdone1
      have hfin_out : (pref ++ em) ++ outBase.drop (pref ++ em).length =
          (pref ++ (if child = n then [] else T₀.pathUp child attV)) ++
          outBase.drop (pref.length + (if child = n then [] else T₀.pathUp child attV).length) := by
        rw [hst, hem_fin, List.length_append]
      sep_apply (congrArg (Assn.list outAddr) hfin_out)
      have hpos_fin : (pref ++ em).length = pref.length + (if child = n then [] else T₀.pathUp child attV).length := by
        rw [hst, hem_fin, List.length_append]
      sep_step -- return pos
    · unfold agAppendStarPathCost; rw [hst]; push_cast; wr_omega

/-! ### Procedure 2.6: `agEmitOneBranch` (straight-line composition, zero nested branches!) -/

/-- Emit `encList` of branch `(i, j)` of `explicitTopApexModel` at `outAddr[pos ..]` and return `pos'`. -/
wram_def agEmitOneBranch (hSegP stemP uturnP starP : ℕ)
    (brOff, brVerts, par, attach, starLeaf, starChild, selIdx, selRows,
     p, q, c1, c2, tr, n, i, kPos, parI, outAddr, pos) {
  lenSlot := pos
  pos := pos + 1
  sl := i * p + kPos
  a := mem[selRows + sl]
  pos := hSegP(brOff, brVerts, q, tr, a, c1, c2 + 1 - c1, 0, outAddr, pos)
  pos := stemP(brOff, brVerts, selRows, p, q, c1, tr, sl, kPos, a, outAddr, pos)
  pos := uturnP(brOff, brVerts, selRows, p, q, c1, c2, tr, i, kPos, parI, a, outAddr, pos)
  sidx := mem[selIdx + sl]
  lf := mem[starLeaf + sidx]
  ch := mem[starChild + sidx]
  attV := mem[attach + lf]
  pos := starP(attV, ch, par, n, outAddr, pos)
  mem[outAddr + lenSlot] := pos - (lenSlot + 1)
  return pos
}

/-- Named bundle for `agEmitOneBranch` and `agEmitTopApex` specifications. -/
structure AgEmitCtx where
  M : MinorModel
  T₀ : RootedTree
  n : ℕ
  numY : ℕ
  p : ℕ
  q : ℕ
  c1 : ℕ
  c2 : ℕ
  tr : ℕ
  par : List ℕ
  attArr : List ℕ
  sLeaf : List ℕ
  sChild : List ℕ
  selIdx : List ℕ
  selRows : List ℕ

/-- Pure branch vertex list for `(i, j)` matching `explicitTopApexModel`. -/
def agEmitBranchVerts (ctx : AgEmitCtx) (i j : ℕ) : List ℕ :=
  let coords := explicitBranchCoords ctx.p ctx.c1 ctx.c2 ctx.selRows i j
  let gridV := coords.flatMap fun rc => ctx.M.branch.getD (agOrientCell ctx.q ctx.tr rc.1 rc.2) []
  let sl := agSlot ctx.p i j
  let sidx := ctx.selIdx.getD sl 0
  let ch := ctx.sChild.getD sidx 0
  let attV := ctx.attArr.getD (ctx.sLeaf.getD sidx 0) 0
  let starV := if ch = ctx.n then [] else ctx.T₀.pathUp ch attV
  gridV ++ starV

/-- Common validity bundle for `AgEmitCtx`. -/
def AgEmitCtx.Valid (ctx : AgEmitCtx) (w : ℕ) : Prop :=
  (ctx.tr = 0 ∨ ctx.tr = 1) ∧
  ValidMarkedRows ctx.q ctx.p ctx.c1 ctx.c2 ctx.selRows ∧
  ctx.T₀.nodes ⊆ Finset.range ctx.n ∧
  ctx.par.length = ctx.n ∧ (∀ v ∈ ctx.T₀.nodes, ctx.par.getD v 0 = ctx.T₀.par v) ∧
  ctx.attArr.length = ctx.numY ∧
  ctx.sLeaf.length = ctx.p ^ 4 ∧ ctx.sChild.length = ctx.p ^ 4 ∧
  ctx.selIdx.length = ctx.p * ctx.p ∧
  (∀ sl < ctx.p * ctx.p,
    let sidx := ctx.selIdx.getD sl 0
    sidx < ctx.p ^ 4 ∧ ctx.sLeaf.getD sidx 0 < ctx.numY ∧
    (ctx.sChild.getD sidx 0 = ctx.n ∨
      (ctx.attArr.getD (ctx.sLeaf.getD sidx 0) 0 ∈ ctx.T₀.nodes ∧
       ctx.sChild.getD sidx 0 ∈ ctx.T₀.nodes ∧
       ctx.T₀.isAnc (ctx.sChild.getD sidx 0) (ctx.attArr.getD (ctx.sLeaf.getD sidx 0) 0)))) ∧
  ctx.q * ctx.q + ctx.numY + ctx.p ^ 4 + ctx.n + 10 < 2 ^ w ∧ 1 < 2 ^ w

def agEmitOneBranchSpec (w : ℕ) : Spec (AgEmitCtx × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (ctx, i, j, outBase, pref) args =>
    let br := agEmitBranchVerts ctx i j
    ⨆ (brOff : ℕ) (brVerts : ℕ) (parA : ℕ) (attA : ℕ) (slA : ℕ) (scA : ℕ) (siA : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, parA, attA, slA, scA, siA, srA,
             ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, i, agPos ctx.p i j, i % 2, outAddr, pref.length] ∧
      ctx.Valid w ∧ i < ctx.p ∧ j < ctx.p ∧
      pref.length + (encList br).length ≤ outBase.length ∧ outBase.length < 2 ^ w⌝ *
      Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list parA ctx.par *
      Assn.list attA ctx.attArr *
      Assn.list slA ctx.sLeaf *
      Assn.list scA ctx.sChild *
      Assn.list siA ctx.selIdx *
      Assn.list srA ctx.selRows *
      Assn.list outAddr (pref ++ outBase.drop pref.length)
  post := fun (ctx, i, j, outBase, pref) args res =>
    let br := agEmitBranchVerts ctx i j
    ⨆ (brOff : ℕ) (brVerts : ℕ) (parA : ℕ) (attA : ℕ) (slA : ℕ) (scA : ℕ) (siA : ℕ) (srA : ℕ) (outAddr : ℕ),
    ⌜args = [brOff, brVerts, parA, attA, slA, scA, siA, srA,
             ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.n, i, agPos ctx.p i j, i % 2, outAddr, pref.length] ∧
      res = pref.length + (encList br).length⌝ *
      Assn.list brOff (offsets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list brVerts (targets (ctx.q * ctx.q + 1) fun y => ctx.M.branch.getD y []) *
      Assn.list parA ctx.par *
      Assn.list attA ctx.attArr *
      Assn.list slA ctx.sLeaf *
      Assn.list scA ctx.sChild *
      Assn.list siA ctx.selIdx *
      Assn.list srA ctx.selRows *
      Assn.list outAddr ((pref ++ encList br) ++ outBase.drop (pref.length + (encList br).length))

def agEmitOneBranchCost (ctx : AgEmitCtx) (i j : ℕ) : ℕ :=
  45 * (agEmitBranchVerts ctx i j).length +
  95 * (explicitBranchCoords ctx.p ctx.c1 ctx.c2 ctx.selRows i j).length + 620

private lemma ag_set_lenSlot {base pref vs : List ℕ} {val : ℕ} :
    ((pref ++ [val] ++ vs) ++ base.drop (pref.length + 1 + vs.length)).set pref.length vs.length =
      (pref ++ encList vs) ++ base.drop (pref.length + (encList vs).length) := by
  have h1 : (pref ++ [val] ++ vs) ++ base.drop (pref.length + 1 + vs.length) =
      pref ++ (val :: (vs ++ base.drop (pref.length + 1 + vs.length))) := by
    simp [List.append_assoc]
  rw [h1, List.set_append]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, encList, List.length_cons,
    List.append_assoc, List.cons_append]
  have heq : pref.length + 1 + vs.length = pref.length + (vs.length + 1) := by wr_omega
  rw [heq]

set_option maxHeartbeats 800000 in
theorem agEmitOneBranch_meets {w : ℕ} {prog : Program} {f hSegP stemP uturnP starP : ℕ}
    (hp : prog.procs[f]? = some (agEmitOneBranch hSegP stemP uturnP starP))
    (hhSeg : Meets w prog hSegP ((agEmitHorizSegSpec w).withCost fun x _ =>
      let M := x.1; let q := x.2.1; let tr := x.2.2.1
      let row := x.2.2.2.1; let colStart := x.2.2.2.2.1
      let count := x.2.2.2.2.2.1; let dir := x.2.2.2.2.2.2.1
      agEmitHorizSegCost
        ((agHorizSegCoords row colStart count dir).flatMap fun rc =>
          M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length count))
    (hstem : Meets w prog stemP ((agEmitStemSpec w).withCost fun x _ =>
      let M := x.1; let p := x.2.1; let q := x.2.2.1; let c1 := x.2.2.2.1
      let tr := x.2.2.2.2.2.1; let R := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.2.2.1
      agEmitStemCost
        ((agStemCoords p c1 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length
        (agStemCoords p c1 R i j).length))
    (huturn : Meets w prog uturnP ((agEmitUTurnSpec w).withCost fun x _ =>
      let M := x.1; let p := x.2.1; let q := x.2.2.1; let c1 := x.2.2.2.1; let c2 := x.2.2.2.2.1
      let tr := x.2.2.2.2.2.1; let R := x.2.2.2.2.2.2.1
      let i := x.2.2.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.2.2.1
      agEmitUTurnCost
        ((agUTurnCoords p c1 c2 R i j).flatMap fun rc => M.branch.getD (agOrientCell q tr rc.1 rc.2) []).length
        (agUTurnCoords p c1 c2 R i j).length))
    (hstar : Meets w prog starP ((agAppendStarPathSpec w).withCost fun x _ =>
      let T₀ := x.1; let n := x.2.1; let attV := x.2.2.1; let child := x.2.2.2.1
      agAppendStarPathCost (if child = n then [] else T₀.pathUp child attV).length)) :
    Meets w prog f ((agEmitOneBranchSpec w).withCost fun x _ =>
      agEmitOneBranchCost x.1 x.2.1 x.2.2.1) := by
  sep_enter ⟨ctx, i, j, outBase, pref⟩ with hctx hi hj hfit houtW
  obtain ⟨htr, hR, hTsub, hparL, hparEq, hattL, hslL, hscL, hsiL, hslotSpec, hfitW, hw1⟩ := hctx
  have ⟨hp1, hpc1, hc12, hc2p, hsrL, _, _⟩ := hR
  wr_set kPos := agPos ctx.p i j
  have hkPos_lt : kPos < ctx.p := agPos_lt hj
  wr_set sl := i * ctx.p + kPos
  have hsl_lt : sl < ctx.p * ctx.p := agSlot_lt hi hj
  wr_set a := ctx.selRows.getD sl 0
  have ha_lt : a < ctx.q := validMarkedRows_getD_lt hR hsl_lt
  have hslot_w : ctx.p * ctx.p ≤ ctx.p ^ 4 := by
    have : ctx.p ^ 4 = (ctx.p * ctx.p) * (ctx.p * ctx.p) := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by wr_omega) (by wr_omega))
  let cellF : ℕ × ℕ → List ℕ := fun rc => ctx.M.branch.getD (agOrientCell ctx.q ctx.tr rc.1 rc.2) []
  wr_set coreC := agHorizSegCoords a ctx.c1 (ctx.c2 + 1 - ctx.c1) 0
  wr_set stemC := agStemCoords ctx.p ctx.c1 ctx.selRows i j
  wr_set utC := agUTurnCoords ctx.p ctx.c1 ctx.c2 ctx.selRows i j
  have hcoords_eq : explicitBranchCoords ctx.p ctx.c1 ctx.c2 ctx.selRows i j = coreC ++ stemC ++ utC :=
    explicitBranchCoords_split ctx.p ctx.c1 ctx.c2 ctx.selRows i j
  wr_set sidx0 := ctx.selIdx.getD sl 0
  wr_set lf0 := ctx.sLeaf.getD sidx0 0
  wr_set ch0 := ctx.sChild.getD sidx0 0
  wr_set attV0 := ctx.attArr.getD lf0 0
  wr_set starV := if ch0 = ctx.n then [] else ctx.T₀.pathUp ch0 attV0
  have hbr_eq : agEmitBranchVerts ctx i j =
      (coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF) ++ starV := by
    unfold agEmitBranchVerts; rw [hcoords_eq]
    simp only [List.flatMap_append, cellF, agSlot, kPos, sl, sidx0, lf0, ch0, attV0, starV]; rfl
  have hbr_len : (agEmitBranchVerts ctx i j).length =
      (coreC.flatMap cellF).length + (stemC.flatMap cellF).length + (utC.flatMap cellF).length + starV.length := by
    rw [hbr_eq]; simp only [List.length_append]
  have hfit_all : pref.length + 1 +
      (coreC.flatMap cellF).length + (stemC.flatMap cellF).length + (utC.flatMap cellF).length + starV.length ≤
      outBase.length := by
    rw [hbr_eq, encList, List.length_cons] at hfit
    simp only [List.length_append] at hfit; wr_omega
  have hout_placeholder : pref ++ outBase.drop pref.length =
      (pref ++ [outBase.getD pref.length 0]) ++ outBase.drop (pref ++ [outBase.getD pref.length 0]).length := by
    have hlt : pref.length < outBase.length := by wr_omega
    rw [List.length_append, List.length_singleton, List.drop_eq_getElem_cons hlt,
      List.getD_eq_getElem _ _ hlt, List.append_assoc, List.singleton_append]
  wr_set pref0 := pref ++ [outBase.getD pref.length 0]
  have hpref0_len : pref0.length = pref.length + 1 := by simp [pref0]
  have hs_spec := hslotSpec sl hsl_lt
  have hsidx0_lt : sidx0 < ctx.p ^ 4 := hs_spec.1
  have hlf0_lt : lf0 < ctx.numY := hs_spec.2.1
  have hch0_spec : ch0 = ctx.n ∨ (attV0 ∈ ctx.T₀.nodes ∧ ch0 ∈ ctx.T₀.nodes ∧ ctx.T₀.isAnc ch0 attV0) := hs_spec.2.2
  have ha_get : ctx.selRows[sl]'(by wr_omega) = a := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hsi_get : ctx.selIdx[sl]'(by wr_omega) = sidx0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hlf_get : ctx.sLeaf[sidx0]'(by wr_omega) = lf0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hch_get : ctx.sChild[sidx0]'(by wr_omega) = ch0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hatt_get : ctx.attArr[lf0]'(by wr_omega) = attV0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hmul_le : i * ctx.p ≤ sl := Nat.le_add_right _ _
  have hcore_col : ∀ t < ctx.c2 + 1 - ctx.c1, (if (0 : ℕ) = 0 then ctx.c1 + t else ctx.c1 - t) < ctx.q :=
    fun t ht => by simp; wr_omega
  have hcore_fit : pref0.length + (coreC.flatMap cellF).length ≤ outBase.length := by wr_omega
  have hstem_fit : (pref0 ++ coreC.flatMap cellF).length + (stemC.flatMap cellF).length ≤ outBase.length := by
    rw [List.length_append]; wr_omega
  have hut_fit : (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF).length + (utC.flatMap cellF).length ≤ outBase.length := by
    simp only [List.length_append]; wr_omega
  have hstar_fit : (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF).length + starV.length ≤ outBase.length := by
    simp only [List.length_append]; wr_omega
  sep_apply (congrArg (Assn.list outAddr) hout_placeholder)
  sep_step; sep_step; sep_step; sep_step -- lenSlot, pos := pos + 1, sl, a
  have hsl_v : sl_1 = sl := hsl_1
  have ha_v : a_1 = a := by rw [ha_1]; simp only [hsl_1]; exact ha_get
  clear ha_1 hsl_1; subst a_1 sl_1
  have hcore_arg : pref.length + 1 = pref0.length := hpref0_len.symm
  sep_step from (ctx.M, ctx.q, ctx.tr, a, ctx.c1, ctx.c2 + 1 - ctx.c1, 0, outBase, pref0)
  have hout1 : (pref0 ++ coreC.flatMap cellF) ++ outBase.drop (pref0.length + (coreC.flatMap cellF).length) =
      (pref0 ++ coreC.flatMap cellF) ++ outBase.drop (pref0 ++ coreC.flatMap cellF).length := by simp
  sep_apply (congrArg (Assn.list outAddr) hout1)
  have hlen1 : pref0.length + (coreC.flatMap cellF).length = (pref0 ++ coreC.flatMap cellF).length := by simp
  sep_step from (ctx.M, ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.selRows, i, j, outBase, pref0 ++ coreC.flatMap cellF)
  have hout2 : ((pref0 ++ coreC.flatMap cellF) ++ stemC.flatMap cellF) ++
      outBase.drop ((pref0 ++ coreC.flatMap cellF).length + (stemC.flatMap cellF).length) =
      (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF) ++
      outBase.drop (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF).length := by
    simp only [List.append_assoc, List.length_append, Nat.add_assoc]
  sep_apply (congrArg (Assn.list outAddr) hout2)
  have hlen2 : (pref0 ++ coreC.flatMap cellF).length + (stemC.flatMap cellF).length =
      (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF).length := by
    simp only [List.length_append, Nat.add_assoc]
  sep_step from (ctx.M, ctx.p, ctx.q, ctx.c1, ctx.c2, ctx.tr, ctx.selRows, i, j, outBase,
    pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF)
  have hout3 : ((pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF) ++ utC.flatMap cellF) ++
      outBase.drop ((pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF).length + (utC.flatMap cellF).length) =
      (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF) ++
      outBase.drop (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF).length := by
    simp only [List.append_assoc, List.length_append, Nat.add_assoc]
  sep_apply (congrArg (Assn.list outAddr) hout3)
  have hlen3 : (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF).length + (utC.flatMap cellF).length =
      (pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF).length := by
    simp only [List.length_append, Nat.add_assoc]
  sep_step -- sidx
  have hs1 : sidx = sidx0 := by rw [hsidx, hsi_get]
  clear hsidx; subst sidx
  sep_step -- lf
  have hl1 : lf = lf0 := by rw [hlf, hlf_get]
  clear hlf; subst lf
  sep_step -- ch
  have hc1 : ch = ch0 := by rw [hch, hch_get]
  clear hch; subst ch
  sep_step -- attV
  have ha1 : attV = attV0 := by rw [hattV, hatt_get]
  clear hattV; subst attV
  sep_step from (ctx.T₀, ctx.n, attV0, ch0, ctx.par, outBase,
    pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF)
  have hout_pre : ((pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF) ++ starV) ++
      outBase.drop ((pref0 ++ coreC.flatMap cellF ++ stemC.flatMap cellF ++ utC.flatMap cellF).length + starV.length) =
      (pref ++ [outBase.getD pref.length 0] ++ agEmitBranchVerts ctx i j) ++
      outBase.drop (pref.length + 1 + (agEmitBranchVerts ctx i j).length) := by
    rw [hbr_eq]; simp only [pref0, List.append_assoc, List.length_append, List.length_singleton, Nat.add_assoc]
  sep_apply (congrArg (Assn.list outAddr) hout_pre)
  have hout_arr_len : ((pref ++ [outBase.getD pref.length 0] ++ agEmitBranchVerts ctx i j) ++
      outBase.drop (pref.length + 1 + (agEmitBranchVerts ctx i j).length)).length = outBase.length := by
    simp only [List.length_append, List.length_singleton, List.length_drop]; wr_omega
  sep_step -- mem[outAddr + lenSlot] := pos - (lenSlot + 1)
  have hsub_len : pos_4 - (pref.length + 1) = (agEmitBranchVerts ctx i j).length := by
    rw [hpos_4]
    simp only [pref0, List.length_append, List.length_cons, List.length_nil, hbr_len,
      coreC, stemC, utC, starV, cellF]; wr_omega
  have hout_post : ((pref ++ [outBase.getD pref.length 0] ++ agEmitBranchVerts ctx i j) ++
      outBase.drop (pref.length + 1 + (agEmitBranchVerts ctx i j).length)).set pref.length
        (pos_4 - (pref.length + 1)) =
      (pref ++ encList (agEmitBranchVerts ctx i j)) ++
      outBase.drop (pref.length + (encList (agEmitBranchVerts ctx i j)).length) := by
    rw [hsub_len]; exact ag_set_lenSlot
  sep_apply (congrArg (Assn.list outAddr) hout_post)
  sep_step -- return pos
  · unfold agEmitOneBranchCost agEmitHorizSegCost agEmitStemCost agEmitUTurnCost agAppendStarPathCost
    rw [hbr_len, hcoords_eq]
    simp only [coreC, stemC, utC, starV, cellF, agHorizSegCoords, List.length_append, List.length_map, List.length_range]
    push_cast; wr_omega
  · rw [hpos_4]
    simp only [pref0, encList, List.length_cons, List.length_append, List.length_nil, hbr_len,
      coreC, stemC, utC, starV, cellF]; wr_omega


end

end MinorDecomp
