module

public import MinorDecomp.Folio.RocBagPrep
public import MinorDecomp.Folio.RocRowQueryDefs
public import MinorDecomp.Grid.ApexGridSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Single apex-peeling attempt via `[KPS, Lemma 5.7]` (`RocBagApex`)

This file implements the apex-peeling step used inside the `Y`-peeling loop of **the rows-or-clique
step of Lemma 14.1** (Section 14): given a valid graph `J`, a nodup list `Y` of vertices in `J`, and
an `apexGrid (apexGridOrder h p)`-minor model `M` in `J - Y` returned by the apex-or-folio step of
Lemma 14.1,
1. `rocBagBuildOffGraph` builds `J_off = inducedSubgraph J (V(J) \ Y)` with back-maps
   `origV` and `origE`.
2. `rocBagMapOffModel` builds `nid` and `newEid`, maps and deduplicates `M` into
   `minorModelAssn` for `rocMappedModel J (V(J) \ Y) M` in `J_off`.
3. `rocBagTryApex` invokes `[KPS, Lemma 5.7]` (`apexGridSpec`) on `(J_off, M_off)` and writes
   at `hp, hp + 1` either `(0, 0)` certifying `(completeGraph h).HasMinor J` or `(1, u)`
   certifying `u < J.n ∧ u ∉ Y ∧ ∃ M', IsTopApexGrid J p u M'`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helper lemmas for `J - Y` and budget bounds -/

/-- When `MU` of length `J.n` marks `v < J.n` with `0` iff `v ∈ Y` and `1` otherwise,
`Wram.inducedGraph J MU`, `Wram.inducedOrigV J MU`, and `Wram.inducedOrigE J MU` agree with
`inducedSubgraph`, `inducedOrigV`, and `rocIndOrigE` on `Finset.range J.n \ Y.toFinset`. -/
theorem inducedGraph_sdiff_eq {J : Graph} (hJ : J.IsValid) {Y MU : List ℕ}
    (_hMU_len : MU.length = J.n)
    (hMU_get : ∀ v < J.n, MU.getD v 0 = if v ∈ Y then 0 else 1) :
    let U := Finset.range J.n \ Y.toFinset
    Wram.inducedGraph J MU = inducedSubgraph J U ∧
    Wram.inducedOrigV J MU = inducedOrigV J U ∧
    Wram.inducedOrigE J MU = rocIndOrigE J U := by
  intro U
  have hP : ∀ v < J.n, Wram.markPred MU v = decide (v ∈ U) := by
    intro v hv
    simp only [Wram.markPred, U, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, hv, true_and]
    rw [hMU_get v hv]
    split_ifs with h <;> simp [h]
  have hQ : ∀ e ∈ J.edges, Wram.inducedEdgePred MU e = rocIndEdgePred U e := by
    intro e he
    have hlt := hJ e he
    simp only [Wram.inducedEdgePred, rocIndEdgePred, hP e.1 hlt.1, hP e.2 hlt.2]
    by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.2 ∈ U <;> simp [h1, h2]
  have hOV : Wram.inducedOrigV J MU = inducedOrigV J U := by
    unfold Wram.inducedOrigV inducedOrigV Wram.subOrigV
    exact List.filter_congr fun v hv => hP v (List.mem_range.mp hv)
  have hOE : Wram.inducedOrigE J MU = rocIndOrigE J U := by
    unfold Wram.inducedOrigE rocIndOrigE Wram.subOrigE
    refine List.filter_congr fun j hj => ?_
    have hj_lt : j < J.m := List.mem_range.mp hj
    have he_mem : J.edges.getD j (0, 0) ∈ J.edges := by
      rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
    exact hQ _ he_mem
  have hG : Wram.inducedGraph J MU = inducedSubgraph J U := by
    unfold Wram.inducedGraph inducedSubgraph Wram.subGraph
    congr 1
    · exact congrArg List.length hOV
    · unfold Wram.subEdges
      have hOE' : Wram.subOrigE J (Wram.inducedEdgePred MU) =
          Wram.subOrigE J (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)) := hOE
      rw [hOE']
      apply List.map_congr_left
      intro j hj
      have hj_lt : j < J.m := (Wram.mem_subOrigE_iff.mp hj).1
      have he_mem : J.edges.getD j (0, 0) ∈ J.edges := by
        rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
      have hlt := hJ _ he_mem
      have hnid1 : Wram.subNewId (Wram.markPred MU) (J.edges.getD j (0, 0)).1 =
          Wram.subNewId (fun v => decide (v ∈ U)) (J.edges.getD j (0, 0)).1 := by
        unfold Wram.subNewId
        congr 1
        exact List.filter_congr fun u hu => hP u (lt_trans (List.mem_range.mp hu) hlt.1)
      have hnid2 : Wram.subNewId (Wram.markPred MU) (J.edges.getD j (0, 0)).2 =
          Wram.subNewId (fun v => decide (v ∈ U)) (J.edges.getD j (0, 0)).2 := by
        unfold Wram.subNewId
        congr 1
        exact List.filter_congr fun u hu => hP u (lt_trans (List.mem_range.mp hu) hlt.2)
      exact Prod.ext hnid1 hnid2
  exact ⟨hG, hOV, hOE⟩

/-- Collapse `minorModelAssn` plus trailing free cells in `brVerts` into three `Assn.block`s. -/
lemma minorModelAssn_le_blocks {brOff brVerts clEdges k nOff eLen : ℕ} {M' : MinorModel}
    (htot : (targets k fun i => M'.branch.getD i []).length ≤ nOff + 1)
    (heLen : M'.edge.length = eLen) :
    minorModelAssn brOff brVerts clEdges k M' *
      Assn.free (brVerts + (targets k fun i => M'.branch.getD i []).length)
        (nOff + 1 - (targets k fun i => M'.branch.getD i []).length) ≤
    Assn.block brOff (k + 1) * Assn.block brVerts (nOff + 1) * Assn.block clEdges eLen := by
  unfold minorModelAssn
  have h1 : Assn.list brOff (offsets k fun i => M'.branch.getD i []) ≤ Assn.block brOff (k + 1) :=
    list_le_block_of_len (length_offsets k _)
  have h2 : Assn.list brVerts (targets k fun i => M'.branch.getD i []) *
      Assn.free (brVerts + (targets k fun i => M'.branch.getD i []).length)
        (nOff + 1 - (targets k fun i => M'.branch.getD i []).length) ≤
      Assn.block brVerts (nOff + 1) := by
    calc _ ≤ Assn.block brVerts (targets k fun i => M'.branch.getD i []).length *
          Assn.block (brVerts + (targets k fun i => M'.branch.getD i []).length)
            (nOff + 1 - (targets k fun i => M'.branch.getD i []).length) :=
        Assn.mul_le_mul_of_le (list_le_block_of_len rfl) (Assn.free_le_block _ _)
      _ = Assn.block brVerts (nOff + 1) := roc_block_merge2 (by wr_omega)
  have h3 : Assn.list clEdges M'.edge ≤ Assn.block clEdges eLen :=
    list_le_block_of_len heLen
  calc _ = Assn.list brOff (offsets k fun i => M'.branch.getD i []) *
        (Assn.list brVerts (targets k fun i => M'.branch.getD i []) *
          Assn.free (brVerts + (targets k fun i => M'.branch.getD i []).length)
            (nOff + 1 - (targets k fun i => M'.branch.getD i []).length)) *
        Assn.list clEdges M'.edge := by ac_rfl
    _ ≤ Assn.block brOff (k + 1) * Assn.block brVerts (nOff + 1) * Assn.block clEdges eLen :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) h3

/-- Space consumed by `rocBagBuildOffGraph`: `keep` (`J.n`) + `Wram.subGraphAssn` (`2 + 2*J.n + 3*J.m`). -/
def rocOffGraphSp (J : Graph) : ℕ :=
  J.n + (2 + 2 * J.n + 3 * J.m)

/-- Space consumed by `rocBagMapOffModel`: `nid`, `newEid`, `seen`, `brOff`, `brVerts`, `clEdges`. -/
def rocMapOffSp (J J_off : Graph) (q : ℕ) : ℕ :=
  J.n + J.m + J_off.n + (q * q + 2) + (J_off.n + 1) + (2 * (q * (q - 1)) + q * q)

/-- Exact time/space budget of `rocBagTryApex`. -/
def rocTryApexBud (C_ag : ℕ × ℕ → ℕ) (h p Jsize yLen mEncLen : ℕ) : ℕ :=
  let q := apexGridOrder h p
  let k := q * q + 1
  let eLen := 2 * (q * (q - 1)) + q * q
  C_ag (h, p) * (Jsize + 1) + 95 * mEncLen + 250 * (Jsize + yLen + k + eLen + 10)

/-- Opaque budget wrapper for `rocBagTryApex` so `sep_step` never unfolds `apexGridOrder`. -/
@[irreducible] def rocTryApexBudOp (C_ag : ℕ × ℕ → ℕ) (h p Jsize yLen mEncLen : ℕ) : ℕ :=
  rocTryApexBud C_ag h p Jsize yLen mEncLen

lemma rocTryApexBudOp_eq (C_ag : ℕ × ℕ → ℕ) (h p Jsize yLen mEncLen : ℕ) :
    rocTryApexBudOp C_ag h p Jsize yLen mEncLen = rocTryApexBud C_ag h p Jsize yLen mEncLen := by
  unfold rocTryApexBudOp; rfl

/-! ## Section 2: Build `J_off = J - Y` (`rocBagBuildOffGraph`) -/

/-- Build `J_off = inducedSubgraph J (V(J) \ Y)` at `cur + J.n` with mark buffer `keep` at `cur`,
returning `cur + J.n + (2 + 2 * J.n + 3 * J.m)`. -/
wram_def rocBagBuildOffGraph (fillP markValP inducedP : ℕ) (jPtr, yPtr, yLen, cur) {
  n := mem[jPtr]
  keep := cur
  ign := fillP(keep, n, 1)
  ign := markValP(yPtr, yLen, keep, 0)
  jOff := keep + n
  endCur := inducedP(jPtr, keep, jOff)
  return endCur
}

/-- Named input for `rocBagBuildOffGraphSpec`. -/
structure RocBagOffGraphInput where
  J : Graph
  Y : List ℕ
  jPtr : ℕ
  yPtr : ℕ
  cur : ℕ

/-- Specification of `rocBagBuildOffGraph`. -/
def rocBagBuildOffGraphSpec (w : ℕ) : Spec RocBagOffGraphInput where
  pre := fun inp args =>
    let sp := rocOffGraphSp inp.J
    let cost := Wram.inducedSubgraphCost inp.J.n inp.J.m + 20 * inp.J.n + 25 * inp.Y.length +
      (2 + 2 * inp.J.n + 3 * inp.J.m) + 120
    ⌜args = [inp.jPtr, inp.yPtr, inp.Y.length, inp.cur] ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.Y, v < inp.J.n) ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.yPtr + inp.Y.length < 2 ^ w ∧
      inp.cur + sp < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.yPtr inp.Y *
    Assn.free inp.cur sp *
    $ (cost : ℤ)
  post := fun inp args v =>
    let U := Finset.range inp.J.n \ inp.Y.toFinset
    let J_off := inducedSubgraph inp.J U
    let origV := inducedOrigV inp.J U
    let origE := rocIndOrigE inp.J U
    ⌜args = [inp.jPtr, inp.yPtr, inp.Y.length, inp.cur] ∧
      v = inp.cur + rocOffGraphSp inp.J⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.yPtr inp.Y *
    Assn.block inp.cur inp.J.n *
    Wram.subGraphAssn (inp.cur + inp.J.n) inp.J.n inp.J.m J_off origV origE

theorem rocBagBuildOffGraph_meets {w : ℕ} {p : Program} {f fillP markValP inducedP : ℕ}
    (hproc : p.procs[f]? = some (rocBagBuildOffGraph fillP markValP inducedP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 20 * x.1.length + 20))
    (hmark : Meets w p markValP ((rocMarkValSpec w).withCost fun x _ => 25 * x.1.length + 15))
    (hinduced : 1 < 2 ^ w → Meets w p inducedP
      ((Wram.inducedSubgraphSpec w).withCost fun x _ => Wram.inducedSubgraphCost x.1.n x.1.m)) :
    Meets w p f (rocBagBuildOffGraphSpec w) := by
  sep_enter ⟨J, Y, jPtr, yPtr, cur⟩ with hJ hYlt hjW hyW hcurW hw1
  have hinduced' := hinduced hw1
  have hcurW' : cur + (J.n + (2 + 2 * J.n + 3 * J.m)) < 2 ^ w := by
    simpa [rocOffGraphSp] using hcurW
  have hfree_split : Assn.free cur (rocOffGraphSp J) =
      Assn.list cur (List.replicate J.n 0) *
      Assn.free (cur + J.n) (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) := by
    have hsum : rocOffGraphSp J = J.n + (1 + 1 + (J.m + J.m) + J.n + J.m + J.n) := by
      unfold rocOffGraphSp; wr_omega
    rw [hsum]
    exact free_split_step (cur + J.n) rfl rfl
  have hJ_split : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 1 + 1) (edgeCells J.edges) :=
    Wram.list_encode_eq jPtr J
  sep_apply hfree_split
  sep_apply hJ_split
  sep_step -- n := mem[jPtr]
  sep_apply hJ_split.symm
  sep_step -- keep := cur
  sep_step from (List.replicate J.n 0, 1) -- fillP(keep, n, 1)
  simp only [List.length_replicate]
  sep_step from (Y, List.replicate J.n 1, 0) with hdst_len hdst_get -- markValP(yPtr, yLen, keep, 0)
  have hdst_len' : dst1.length = J.n := by simpa using hdst_len
  have hmark_eq := inducedGraph_sdiff_eq hJ hdst_len' (fun v hv => by
    have h1 := hdst_get v (by simpa using hv)
    rw [List.getD_eq_getElem (List.replicate J.n 1) 0 (by simp [hv]), List.getElem_replicate] at h1
    exact h1)
  sep_step -- jOff := keep + n
  have hj2 : jPtr + 1 + 1 < 2 ^ w := by
    have : 2 ≤ J.encode.length := by simp [Graph.encode, encPairs]
    wr_omega
  sep_apply (roc_free_eq_tank_mul_debt (cur + J.n) (1 + 1 + (J.m + J.m) + J.n + J.m + J.n))
  sep_step from (J, dst1, 0) -- inducedP(jPtr, keep, jOff)
  sep_apply (list_le_block_of_len hdst_len')
  rw [hmark_eq.1, hmark_eq.2.1, hmark_eq.2.2]
  sep_step -- return endCur
  unfold rocOffGraphSp; wr_omega

/-! ## Section 3: Build `nid`/`newEid` and map `M` into `J_off` (`rocBagMapOffModel`) -/

/-- Build `nid`, `newEid`, and unpack/deduplicate `M` into `minorModelAssn` for `J_off`,
returning `cur + rocMapOffSp J J_off q`. -/
wram_def rocBagMapOffModel (buildNidP buildNeidP unpackP : ℕ)
    (q, jPtr, jOffPtr, mPtr, cur) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  nOff := mem[jOffPtr]
  mOff := mem[jOffPtr + 1]
  ov := jOffPtr + 2 + m + m
  oe := ov + n
  nid := cur
  ign := buildNidP(ov, nOff, nid)
  newEid := nid + n
  ign := buildNeidP(oe, mOff, newEid)
  seen := newEid + m
  k := q * q + 1
  qm1 := q - 1
  eLen := 2 * (q * qm1) + q * q
  brOff := seen + nOff
  brVerts := brOff + k + 1
  clEdges := brVerts + nOff + 1
  ign := unpackP(mPtr, nid, newEid, seen, brOff, brVerts, clEdges)
  return clEdges + eLen
}

/-- Named input for `rocBagMapOffModelSpec`. -/
structure RocBagMapModelInput where
  q : ℕ
  J : Graph
  U : Finset ℕ
  M : MinorModel
  jPtr : ℕ
  jOffPtr : ℕ
  mPtr : ℕ
  cur : ℕ

/-- Specification of `rocBagMapOffModel`. -/
def rocBagMapOffModelSpec (w : ℕ) : Spec RocBagMapModelInput where
  pre := fun inp args =>
    let J_off := inducedSubgraph inp.J inp.U
    let origV := inducedOrigV inp.J inp.U
    let origE := rocIndOrigE inp.J inp.U
    let sp := rocMapOffSp inp.J J_off inp.q
    let cost := 90 * inp.M.encode.length + 100 * (inp.q * inp.q + 1) +
      25 * J_off.n + 30 * J_off.m + 290
    ⌜args = [inp.q, inp.jPtr, inp.jOffPtr, inp.mPtr, inp.cur] ∧
      2 ≤ inp.q ∧ inp.J.IsValid ∧
      inp.M.IsModel (apexGrid inp.q) inp.J ∧
      (∀ x < (apexGrid inp.q).n, ∀ v ∈ inp.M.branchSet x, v ∈ inp.U) ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.jOffPtr + (2 + 2 * inp.J.n + 3 * inp.J.m) < 2 ^ w ∧
      inp.mPtr + inp.M.encode.length < 2 ^ w ∧
      inp.cur + sp < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Wram.subGraphAssn inp.jOffPtr inp.J.n inp.J.m J_off origV origE *
    Assn.list inp.mPtr inp.M.encode *
    Assn.free inp.cur sp *
    $ (cost : ℤ)
  post := fun inp args v =>
    let J_off := inducedSubgraph inp.J inp.U
    let origV := inducedOrigV inp.J inp.U
    let origE := rocIndOrigE inp.J inp.U
    let M' := rocMappedModel inp.J inp.U inp.M
    let k := inp.q * inp.q + 1
    let totLen := (targets k fun i => M'.branch.getD i []).length
    let pBrOff := inp.cur + inp.J.n + inp.J.m + J_off.n
    let pBrVerts := pBrOff + k + 1
    let pClEdges := pBrVerts + J_off.n + 1
    ⌜args = [inp.q, inp.jPtr, inp.jOffPtr, inp.mPtr, inp.cur] ∧
      v = inp.cur + rocMapOffSp inp.J J_off inp.q⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Wram.subGraphAssn inp.jOffPtr inp.J.n inp.J.m J_off origV origE *
    Assn.list inp.mPtr inp.M.encode *
    Assn.block inp.cur (inp.J.n + inp.J.m + J_off.n) *
    minorModelAssn pBrOff pBrVerts pClEdges k M' *
    Assn.free (pBrVerts + totLen) (J_off.n + 1 - totLen)

theorem rocBagMapOffModel_meets {w : ℕ} {p : Program}
    {f buildNidP buildNeidP unpackP : ℕ}
    (hproc : p.procs[f]? = some (rocBagMapOffModel buildNidP buildNeidP unpackP))
    (hnid : Meets w p buildNidP ((rocBuildNewIdSpec w).withCost fun x _ => 25 * (inducedOrigV x.1 x.2).length + 15))
    (hneid : Meets w p buildNeidP ((rocBuildNewEidSpec w).withCost fun x _ => 30 * x.1.length + 20))
    (hunpack : Meets w p unpackP (rocUnpackMapModelSpec w)) :
    Meets w p f (rocBagMapOffModelSpec w) := by
  sep_enter ⟨q, J, U, M, jPtr, jOffPtr, mPtr, cur⟩
    with hq2 hJ hM hMU hjW hjOffW hmW hcurW hw1
  wr_set J_off := inducedSubgraph J U
  wr_set origV := inducedOrigV J U
  wr_set origE := rocIndOrigE J U
  wr_set M' := rocMappedModel J U M
  wr_set k := q * q + 1
  wr_set eLen := 2 * (q * (q - 1)) + q * q
  have hAG_n : (apexGrid q).n = k := rfl
  have hAG_m : (apexGrid q).m = eLen := by rw [apexGrid_m_eq, grid_m_eq]
  have hM_br_len : M.branch.length = k := hM.1
  have hM_ed_len : M.edge.length = eLen := by rw [hM.2.1, hAG_m]
  have hov_len : origV.length = J_off.n := rfl
  have hoe_len : origE.length = J_off.m := (Wram.subGraph_m J _ _).symm
  have hcurW' : cur + (J.n + J.m + J_off.n + (k + 1) + (J_off.n + 1) + eLen) < 2 ^ w := by
    simpa [rocMapOffSp, k, eLen] using hcurW
  have hq_sq_le : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
  have hq_le_sq : q ≤ q * q := Nat.le_mul_self q
  wr_set pNeid := cur + J.n
  wr_set pSeen := pNeid + J.m
  wr_set pBrOff := pSeen + J_off.n
  wr_set pBrVerts := pBrOff + k + 1
  wr_set pClEdges := pBrVerts + J_off.n + 1
  have hfree_split : Assn.free cur (rocMapOffSp J J_off q) =
      Assn.list cur (List.replicate J.n 0) *
      Assn.list pNeid (List.replicate J.m 0) *
      Assn.list pSeen (List.replicate J_off.n 0) *
      Assn.free pBrOff (k + 1) *
      Assn.free pBrVerts (J_off.n + 1) *
      Assn.free pClEdges eLen := by
    have hsum : rocMapOffSp J J_off q =
        J.n + (J.m + (J_off.n + ((k + 1) + ((J_off.n + 1) + eLen)))) := by
      unfold rocMapOffSp; dsimp only [k, eLen]; wr_omega
    rw [hsum]; simp only [mul_assoc]
    refine free_split_step pNeid rfl ?_
    refine free_split_step pSeen rfl ?_
    refine free_split_step pBrOff rfl ?_
    refine free_split_step pBrVerts (by dsimp only [pBrVerts]; wr_omega) ?_
    refine free_split_step pClEdges (by dsimp only [pClEdges]; wr_omega) rfl
  have hJ_split : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 1 + 1) (edgeCells J.edges) :=
    Wram.list_encode_eq jPtr J
  sep_apply hfree_split
  sep_apply hJ_split
  sep_step -- n := mem[jPtr]
  sep_step -- m := mem[jPtr + 1]
  sep_apply hJ_split.symm
  unfold Wram.subGraphAssn
  have hOff_split : Assn.list jOffPtr J_off.encode =
      (jOffPtr ↦ J_off.n) * ((jOffPtr + 1) ↦ J_off.m) *
      Assn.list (jOffPtr + 1 + 1) (edgeCells J_off.edges) :=
    Wram.list_encode_eq jOffPtr J_off
  sep_apply hOff_split
  sep_step -- nOff := mem[jOffPtr]
  sep_step -- mOff := mem[jOffPtr + 1]
  sep_apply hOff_split.symm
  sep_step -- ov := jOffPtr + 2 + m + m
  have hov_eq : ov = jOffPtr + 1 + 1 + (J.m + J.m) := by wr_omega
  rw [hov_eq] at *
  sep_step -- oe := ov + n
  sep_step -- nid := cur
  have hov_le : origV.length ≤ J.n := Wram.subOrigV_length_le J.n _
  have hov_w : jOffPtr + 1 + 1 + (J.m + J.m) + origV.length < 2 ^ w := by wr_omega
  sep_step from (J, U) with _ hnid_len hnid_get -- buildNidP
  clear hov_w
  sep_step -- newEid := nid + n
  have hoe_nd : origE.Nodup := Wram.subOrigE_nodup J _
  have hoe_lt : ∀ e ∈ origE, e < J.m := fun e he => (Wram.mem_subOrigE_iff.mp he).1
  have hoe_le : origE.length ≤ J.m := Wram.subOrigE_length_le J _
  have hoe_w : jOffPtr + 1 + 1 + (J.m + J.m) + J.n + origE.length < 2 ^ w := by wr_omega
  sep_step from (origE, J.m) with _ hne_len hne_get -- buildNeidP
  clear hoe_w
  sep_step -- seen := newEid + m
  sep_step -- k := q * q + 1
  sep_step -- qm1 := q - 1
  sep_step -- eLen := 2 * (q * qm1) + q * q
  sep_step -- brOff := seen + nOff
  sep_step -- brVerts := brOff + k + 1
  sep_step -- clEdges := brVerts + nOff + 1
  have hcl_eq : clEdges = pClEdges := by
    dsimp only [pClEdges, pBrVerts, pBrOff, pSeen, pNeid, k]; wr_omega
  have heLen_eq : eLen_1 = eLen := by
    dsimp only [eLen]; exact heLen_1
  have hcl_ret_w : clEdges + eLen_1 < 2 ^ w := by
    rw [hcl_eq, heLen_eq]; dsimp only [pClEdges, pBrVerts, pBrOff, pSeen, pNeid]; wr_omega
  -- Establish branch/edge membership and total targets bound for `rocUnpackMapModel`
  have hbr_in : ∀ br ∈ M.branch, ∀ v ∈ br, v < J.n ∧ v ∈ U := by
    intro br hbr v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hbr
    have hv' : v ∈ M.branchSet x := by
      change v ∈ M.branch.getD x []
      rwa [List.getD_eq_getElem _ _ hx]
    exact ⟨hM.2.2.1 x (by wr_omega) v hv', hMU x (by wr_omega) v hv'⟩
  have hed_in : ∀ e ∈ M.edge, e ∈ rocIndOrigE J U := by
    intro e he
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp he
    have hj_m : j < (apexGrid q).m := by wr_omega
    obtain ⟨hmJ, a, ha, b, hb, hjoins⟩ := hM.2.2.2.2.2 ⟨j, hj_m⟩
    have hlt := apexGrid_isValid q _ (List.getElem_mem hj_m)
    have he_eq : M.edge.getD j 0 = e := by rw [List.getD_eq_getElem _ _ hj, hget]
    have he_lt : e < J.m := he_eq ▸ hmJ
    have hfin : (⟨M.edge.getD j 0, hmJ⟩ : Fin J.m) = ⟨e, he_lt⟩ := Fin.ext he_eq
    rw [hfin] at hjoins
    refine Wram.mem_subOrigE_iff.mpr ⟨he_lt, ?_⟩
    rw [List.getD_eq_getElem _ _ he_lt]
    unfold rocIndEdgePred; rw [decide_eq_true_eq]
    have haU : a ∈ U := hMU _ hlt.1 a ha
    have hbU : b ∈ U := hMU _ hlt.2 b hb
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ haU, h2 ▸ hbU⟩
    · exact ⟨h1 ▸ hbU, h2 ▸ haU⟩
  have htot_le : (targets M.branch.length fun i => M'.branch.getD i []).length ≤ J_off.n + 1 := by
    have h1 := rocMappedModel_targets_length_le (apexGrid_isValid q) hJ hM hMU
    rw [hM_br_len, ← hAG_n]
    exact h1.trans (Nat.le_succ _)
  have hbo_w : pBrOff + (M.branch.length + 1) < 2 ^ w := by
    dsimp only [pBrOff, pSeen, pNeid]; wr_omega
  have hce_w : pClEdges + M.edge.length < 2 ^ w := by
    dsimp only [pClEdges, pBrVerts, pBrOff, pSeen, pNeid]; wr_omega
  have hk_w : M.branch.length + 1 < 2 ^ w := by wr_omega
  have hbv_w : pBrVerts + (J_off.n + 1) < 2 ^ w := by
    dsimp only [pBrVerts, pBrOff, pSeen, pNeid]; wr_omega
  have hseen_w : pSeen + J_off.n < 2 ^ w := by
    dsimp only [pSeen, pNeid]; wr_omega
  have hne_w : pNeid + J.m < 2 ^ w := by
    dsimp only [pNeid]; wr_omega
  have hnid_w : cur + J.n < 2 ^ w := by wr_omega
  sep_apply (show Assn.free pBrOff (k + 1) = Assn.free pBrOff (M.branch.length + 1) by rw [hM_br_len])
  sep_apply (show Assn.free pClEdges eLen = Assn.free pClEdges M.edge.length by rw [hM_ed_len])
  sep_step from (⟨J, U, M, nid1, newEid_1, mPtr, cur, pNeid, pSeen, pBrOff, pBrVerts, pClEdges⟩ :
    RocUnpackMapModelInput) -- unpackP
  clear hbo_w hce_w hk_w hbv_w hseen_w hne_w hnid_w
  rw [hM_br_len]
  -- Merge `nid1`, `newEid_1`, and `seen` block into `Assn.block cur (J.n + J.m + J_off.n)`
  have hblk_merge : Assn.list cur nid1 * Assn.list pNeid newEid_1 * Assn.block pSeen J_off.n ≤
      Assn.block cur (J.n + J.m + J_off.n) := by
    calc _ ≤ Assn.block cur J.n * Assn.block pNeid J.m * Assn.block pSeen J_off.n :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (list_le_block_of_len hnid_len)
          (list_le_block_of_len hne_len)) le_rfl
      _ = Assn.block cur (J.n + J.m + J_off.n) := by
        dsimp only [pSeen, pNeid]
        rw [block_chain rfl rfl, block_chain (by wr_omega) rfl]
  sep_apply hblk_merge
  have hsub_fold : Assn.list jOffPtr J_off.encode *
      Assn.block (jOffPtr + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
      Assn.list (jOffPtr + 1 + 1 + (J.m + J.m)) origV *
      Assn.block (jOffPtr + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
      Assn.list (jOffPtr + 1 + 1 + (J.m + J.m) + J.n) origE *
      Assn.block (jOffPtr + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
      Assn.block (jOffPtr + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n =
      Wram.subGraphAssn jOffPtr J.n J.m J_off origV origE := rfl
  sep_apply hsub_fold
  sep_step -- return clEdges + eLen
  rw [hcl_eq, heLen_eq]; dsimp only [pClEdges, pBrVerts, pBrOff, pSeen, pNeid, rocMapOffSp, k, eLen, J_off]; wr_omega

/-! ## Section 4: Setup helper (`rocBagTryApexSetup`) and apex attempt (`rocBagTryApex`) -/

/-- Valid result written by `rocBagTryApex` at `hp, hp + 1`:
either `(0, 0)` certifying `(completeGraph h).HasMinor J`,
or `(1, u)` certifying `u < J.n`, `u ∉ Y`, and `∃ M', IsTopApexGrid J p u M'`. -/
def IsRocTryApexResult (h p : ℕ) (J : Graph) (Y : List ℕ) (tag u : ℕ) : Prop :=
  (tag = 0 ∧ (completeGraph h).HasMinor J) ∨
  (tag = 1 ∧ u < J.n ∧ u ∉ Y ∧ ∃ M' : MinorModel, IsTopApexGrid J p u M')

/-- Setup helper for `rocBagTryApex`: stores `[jOffPtr, ov, brOff, brVerts, clEdges]` at `metaPtr`,
builds `J_off = J - Y` and maps `M` into `J_off` starting at `metaPtr + 5`, and returns `cur2`. -/
wram_def rocBagTryApexSetup (offGraphP mapModelP : ℕ)
    (q, jPtr, yPtr, yLen, mPtr, metaPtr) {
  cur0 := metaPtr + 5
  cur1 := offGraphP(jPtr, yPtr, yLen, cur0)
  n := mem[jPtr]
  m := mem[jPtr + 1]
  jOffPtr := cur0 + n
  nOff := mem[jOffPtr]
  ov := jOffPtr + 2 + m + m
  cur2 := mapModelP(q, jPtr, jOffPtr, mPtr, cur1)
  k := q * q + 1
  brOff := cur1 + n + m + nOff
  brVerts := brOff + k + 1
  clEdges := brVerts + nOff + 1
  mem[metaPtr] := jOffPtr
  mem[metaPtr + 1] := ov
  mem[metaPtr + 2] := brOff
  mem[metaPtr + 3] := brVerts
  mem[metaPtr + 4] := clEdges
  return cur2
}

/-- Named input for `rocBagTryApexSetupSpec`. -/
structure RocBagTryApexSetupInput where
  q : ℕ
  J : Graph
  Y : List ℕ
  M : MinorModel
  jPtr : ℕ
  yPtr : ℕ
  mPtr : ℕ
  metaPtr : ℕ

/-- Combined space consumed by `rocBagTryApexSetup` (5-word header + off-graph + mapped model). -/
def rocTryApexSetupSp (J : Graph) (Y : List ℕ) (q : ℕ) : ℕ :=
  let J_off := inducedSubgraph J (Finset.range J.n \ Y.toFinset)
  5 + rocOffGraphSp J + rocMapOffSp J J_off q

/-- Opaque scratch-pad bundle returned by `rocBagTryApexSetup`, collapsing back with
`meta`, `J_off.encode`, `origV`, and `minorModelAssn` into `Assn.block metaPtr (rocTryApexSetupSp J Y q)`. -/
@[irreducible] def rocTryApexSetupPad (metaPtr q : ℕ) (J : Graph) (Y : List ℕ) (M : MinorModel) : Assn :=
  let U := Finset.range J.n \ Y.toFinset
  let J_off := inducedSubgraph J U
  let origV := inducedOrigV J U
  let origE := rocIndOrigE J U
  let M' := rocMappedModel J U M
  let k := q * q + 1
  let totLen := (targets k fun i => M'.branch.getD i []).length
  let cur0 := metaPtr + 5
  let pJOff := cur0 + J.n
  let pCur1 := cur0 + rocOffGraphSp J
  let pBrVerts := pCur1 + J.n + J.m + J_off.n + k + 1
  Assn.block cur0 J.n *
  Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
  Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
  Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
  Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
  Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n *
  Assn.block pCur1 (J.n + J.m + J_off.n) *
  Assn.free (pBrVerts + totLen) (J_off.n + 1 - totLen)

/-- Specification of `rocBagTryApexSetup`. -/
def rocBagTryApexSetupSpec (w : ℕ) : Spec RocBagTryApexSetupInput where
  pre := fun inp args =>
    let U := Finset.range inp.J.n \ inp.Y.toFinset
    let J_off := inducedSubgraph inp.J U
    let sp := rocTryApexSetupSp inp.J inp.Y inp.q
    let cost :=
      (Wram.inducedSubgraphCost inp.J.n inp.J.m + 20 * inp.J.n + 25 * inp.Y.length +
        (2 + 2 * inp.J.n + 3 * inp.J.m) + 120) +
      (90 * inp.M.encode.length + 100 * (inp.q * inp.q + 1) + 25 * J_off.n + 30 * J_off.m + 290) + 160
    ⌜args = [inp.q, inp.jPtr, inp.yPtr, inp.Y.length, inp.mPtr, inp.metaPtr] ∧
      2 ≤ inp.q ∧ inp.J.IsValid ∧ (∀ v ∈ inp.Y, v < inp.J.n) ∧
      inp.M.IsModel (apexGrid inp.q) inp.J ∧
      (∀ x < (apexGrid inp.q).n, Disjoint (inp.M.branchSet x) (inp.Y.toFinset : Set ℕ)) ∧
      inp.jPtr + inp.J.encode.length < 2 ^ w ∧
      inp.yPtr + inp.Y.length < 2 ^ w ∧
      inp.mPtr + inp.M.encode.length < 2 ^ w ∧
      inp.metaPtr + sp < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.yPtr inp.Y *
    Assn.list inp.mPtr inp.M.encode *
    Assn.free inp.metaPtr sp *
    $ (cost : ℤ)
  post := fun inp args v =>
    let U := Finset.range inp.J.n \ inp.Y.toFinset
    let J_off := inducedSubgraph inp.J U
    let origV := inducedOrigV inp.J U
    let M' := rocMappedModel inp.J U inp.M
    let k := inp.q * inp.q + 1
    let cur0 := inp.metaPtr + 5
    let pJOff := cur0 + inp.J.n
    let pOv := pJOff + 1 + 1 + (inp.J.m + inp.J.m)
    let pCur1 := cur0 + rocOffGraphSp inp.J
    let pBrOff := pCur1 + inp.J.n + inp.J.m + J_off.n
    let pBrVerts := pBrOff + k + 1
    let pClEdges := pBrVerts + J_off.n + 1
    ⌜args = [inp.q, inp.jPtr, inp.yPtr, inp.Y.length, inp.mPtr, inp.metaPtr] ∧
      v = inp.metaPtr + rocTryApexSetupSp inp.J inp.Y inp.q⌝ *
    Assn.list inp.jPtr inp.J.encode *
    Assn.list inp.yPtr inp.Y *
    Assn.list inp.mPtr inp.M.encode *
    Assn.list inp.metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] *
    Assn.list pJOff J_off.encode *
    Assn.list pOv origV *
    minorModelAssn pBrOff pBrVerts pClEdges k M' *
    rocTryApexSetupPad inp.metaPtr inp.q inp.J inp.Y inp.M

theorem rocBagTryApexSetup_meets {w : ℕ} {prog : Program}
    {f offGraphP mapModelP : ℕ}
    (hproc : prog.procs[f]? = some (rocBagTryApexSetup offGraphP mapModelP))
    (hoff : Meets w prog offGraphP (rocBagBuildOffGraphSpec w))
    (hmap : Meets w prog mapModelP (rocBagMapOffModelSpec w)) :
    Meets w prog f (rocBagTryApexSetupSpec w) := by
  sep_enter ⟨q, J, Y, M, jPtr, yPtr, mPtr, metaPtr⟩
    with hq2 hJ hYlt hM hMdisj hjW hyW hmW hcurW hw1
  wr_set U := Finset.range J.n \ Y.toFinset
  wr_set J_off := inducedSubgraph J U
  wr_set origV := inducedOrigV J U
  wr_set origE := rocIndOrigE J U
  wr_set M' := rocMappedModel J U M
  wr_set k := q * q + 1
  wr_set offSp := rocOffGraphSp J
  wr_set mapSp := rocMapOffSp J J_off q
  wr_set pCur0 := metaPtr + 5
  wr_set pCur1 := pCur0 + offSp
  wr_set pJOff := pCur0 + J.n
  wr_set pOv := pJOff + 1 + 1 + (J.m + J.m)
  wr_set pBrOff := pCur1 + J.n + J.m + J_off.n
  wr_set pBrVerts := pBrOff + k + 1
  wr_set pClEdges := pBrVerts + J_off.n + 1
  have hcurW' : metaPtr + (5 + offSp + mapSp) < 2 ^ w := by
    simpa [rocTryApexSetupSp, offSp, mapSp] using hcurW
  have hMU : ∀ x < (apexGrid q).n, ∀ v ∈ M.branchSet x, v ∈ U := fun x hx v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hM.2.2.1 x hx v hv),
      fun hvY => Set.disjoint_left.mp (hMdisj x hx) hv hvY⟩
  have hfree_split : Assn.free metaPtr (rocTryApexSetupSp J Y q) =
      Assn.list metaPtr (List.replicate 5 0) *
      Assn.free pCur0 offSp *
      Assn.free pCur1 mapSp := by
    have hsum : rocTryApexSetupSp J Y q = 5 + (offSp + mapSp) := by
      unfold rocTryApexSetupSp; dsimp only [offSp, mapSp, J_off, U]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add']
    dsimp only [pCur0, pCur1]
    rw [show Assn.free metaPtr 5 = Assn.list metaPtr (List.replicate 5 0) from rfl, mul_assoc]
  sep_apply hfree_split
  clear hfree_split
  sep_step -- cur0 := metaPtr + 5
  have hoff_w : pCur0 + offSp < 2 ^ w := by dsimp only [pCur0]; wr_omega
  sep_step from (⟨J, Y, jPtr, yPtr, pCur0⟩ : RocBagOffGraphInput) -- cur1 := offGraphP(...)
  clear hoff_w
  have hcur1_eq : cur1 = pCur1 := by rw [hcur1]
  rw [hcur1_eq] at *
  have hJ_split : Assn.list jPtr J.encode =
      (jPtr ↦ J.n) * ((jPtr + 1) ↦ J.m) * Assn.list (jPtr + 1 + 1) (edgeCells J.edges) :=
    Wram.list_encode_eq jPtr J
  sep_apply hJ_split
  sep_step -- n := mem[jPtr]
  sep_step -- m := mem[jPtr + 1]
  sep_apply hJ_split.symm
  clear hJ_split
  have hjOff_lt : pCur0 + J.n < 2 ^ w := by dsimp only [pCur0, offSp, rocOffGraphSp] at *; wr_omega
  sep_step -- jOffPtr := cur0 + n
  clear hjOff_lt
  unfold Wram.subGraphAssn
  have hOff_split : Assn.list pJOff J_off.encode =
      (pJOff ↦ J_off.n) * ((pJOff + 1) ↦ J_off.m) *
      Assn.list (pJOff + 1 + 1) (edgeCells J_off.edges) :=
    Wram.list_encode_eq pJOff J_off
  sep_apply hOff_split
  sep_step -- nOff := mem[jOffPtr]
  sep_apply hOff_split.symm
  clear hOff_split
  have hsub_fold : Assn.list pJOff J_off.encode *
      Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
      Assn.list (pJOff + 1 + 1 + (J.m + J.m)) origV *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
      Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n =
      Wram.subGraphAssn pJOff J.n J.m J_off origV origE := rfl
  sep_apply hsub_fold
  clear hsub_fold
  have hov_w : pJOff + 2 + J.m + J.m < 2 ^ w := by
    dsimp only [pJOff, pCur0, offSp, rocOffGraphSp] at *; wr_omega
  sep_step -- ov := jOffPtr + 2 + m + m
  have hov_eq : ov = pOv := by dsimp only [pOv]; wr_omega
  rw [hov_eq] at *
  clear hov_w
  have hjOff_w : pJOff + (2 + 2 * J.n + 3 * J.m) < 2 ^ w := by
    dsimp only [pJOff, pCur0, offSp, rocOffGraphSp] at *; wr_omega
  have hmap_w : pCur1 + mapSp < 2 ^ w := by dsimp only [pCur1, pCur0]; wr_omega
  sep_step from (⟨q, J, U, M, jPtr, pJOff, mPtr, pCur1⟩ : RocBagMapModelInput) -- cur2 := mapModelP(...)
  clear hjOff_w hmap_w
  have hq_sq_w : q * q + 1 < 2 ^ w := by dsimp only [mapSp, rocMapOffSp] at *; wr_omega
  have hbo_w : pCur1 + J.n + J.m + J_off.n < 2 ^ w := by dsimp only [pCur1, pCur0, mapSp, rocMapOffSp] at *; wr_omega
  have hbv_w : pBrOff + k + 1 < 2 ^ w := by dsimp only [pBrOff, pCur1, pCur0, mapSp, rocMapOffSp, k] at *; wr_omega
  have hce_w : pBrVerts + J_off.n + 1 < 2 ^ w := by dsimp only [pBrVerts, pBrOff, pCur1, pCur0, mapSp, rocMapOffSp, k] at *; wr_omega
  sep_step -- k := q * q + 1
  sep_step -- brOff := cur1 + n + m + nOff
  sep_step -- brVerts := brOff + k + 1
  sep_step -- clEdges := brVerts + nOff + 1
  clear hq_sq_w hbo_w hbv_w hce_w
  sep_apply (show Assn.list metaPtr (List.replicate 5 0) =
      (metaPtr ↦ 0) * ((metaPtr + 1) ↦ 0) * ((metaPtr + 2) ↦ 0) *
      ((metaPtr + 3) ↦ 0) * ((metaPtr + 4) ↦ 0) by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one,
      Nat.add_assoc, mul_assoc])
  sep_step -- mem[metaPtr] := jOffPtr
  sep_step -- mem[metaPtr + 1] := ov
  sep_step -- mem[metaPtr + 2] := brOff
  sep_step -- mem[metaPtr + 3] := brVerts
  sep_step -- mem[metaPtr + 4] := clEdges
  sep_apply (show (metaPtr ↦ pJOff) * ((metaPtr + 1) ↦ pOv) * ((metaPtr + 2) ↦ pBrOff) *
      ((metaPtr + 3) ↦ pBrVerts) * ((metaPtr + 4) ↦ pClEdges) =
      Assn.list metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc])
  unfold Wram.subGraphAssn
  have hpad_fold :
      Assn.block pCur0 J.n *
      Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
      Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
      Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n *
      Assn.block pCur1 (J.n + J.m + J_off.n) *
      Assn.free (pBrVerts + (targets k fun i => M'.branch.getD i []).length)
        (J_off.n + 1 - (targets k fun i => M'.branch.getD i []).length) =
      rocTryApexSetupPad metaPtr q J Y M := by
    unfold rocTryApexSetupPad; rfl
  sep_apply hpad_fold
  sep_step -- return cur2
  · dsimp only [J_off, k]; push_cast; wr_omega
  · rw [hcur2]; unfold rocTryApexSetupSp; dsimp only [pCur1, pCur0, offSp, U]; wr_omega

/-- Run `[KPS, Lemma 5.7]` on `J - Y` with the mapped `apexGrid q`-minor model `M`,
writing `(0, 0)` (for `K_h ≤_m J`) or `(1, u)` (for top-apex `u ∈ V(J) \ Y`) at `hp, hp + 1`,
and returning `endHp`. -/
wram_def rocBagTryApex (setupP apexGridP : ℕ)
    (h, p, q, jPtr, yPtr, yLen, mPtr, hp) {
  metaPtr := hp + 2
  cur2 := setupP(q, jPtr, yPtr, yLen, mPtr, metaPtr)
  jOffPtr := mem[metaPtr]
  ov := mem[metaPtr + 1]
  brOff := mem[metaPtr + 2]
  brVerts := mem[metaPtr + 3]
  clEdges := mem[metaPtr + 4]
  endHp := apexGridP(h, p, jOffPtr, brOff, brVerts, clEdges, cur2)
  agOut := mem[cur2]
  tag := mem[agOut]
  if tag == 0 {
    mem[hp] := 0
    mem[hp + 1] := 0
    return endHp
  } else {
    u0 := mem[agOut + 1]
    u := mem[ov + u0]
    mem[hp] := 1
    mem[hp + 1] := u
    return endHp
  }
}

/-- Named input for `rocBagTryApexSpec`. -/
structure RocBagTryApexInput where
  h : ℕ
  p : ℕ
  J : Graph
  Y : List ℕ
  M : MinorModel
  r : ℕ

/-- Specification of `rocBagTryApex`. -/
def rocBagTryApexSpec (w : ℕ) (C_ag : ℕ × ℕ → ℕ) : Spec RocBagTryApexInput where
  pre := fun inp args =>
    let q := apexGridOrder inp.h inp.p
    let bud := rocTryApexBudOp C_ag inp.h inp.p inp.J.size inp.Y.length inp.M.encode.length
    ⨆ (jPtr : ℕ) (yPtr : ℕ) (mPtr : ℕ) (hp : ℕ),
    ⌜args = [inp.h, inp.p, q, jPtr, yPtr, inp.Y.length, mPtr, hp] ∧
      inp.J.IsValid ∧ (∀ v ∈ inp.Y, v < inp.J.n) ∧
      inp.M.IsModel (apexGrid q) inp.J ∧
      (∀ x < (apexGrid q).n, Disjoint (inp.M.branchSet x) (inp.Y.toFinset : Set ℕ)) ∧
      jPtr + inp.J.encode.length < 2 ^ w ∧
      yPtr + inp.Y.length < 2 ^ w ∧
      mPtr + inp.M.encode.length < 2 ^ w ∧
      inp.h < 2 ^ w ∧ inp.p < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list yPtr inp.Y *
    Assn.list mPtr inp.M.encode *
    Assn.free hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let q := apexGridOrder inp.h inp.p
    let bud := rocTryApexBudOp C_ag inp.h inp.p inp.J.size inp.Y.length inp.M.encode.length
    ⨆ (jPtr : ℕ) (yPtr : ℕ) (mPtr : ℕ) (hp : ℕ) (tag : ℕ) (u : ℕ),
    ⌜args = [inp.h, inp.p, q, jPtr, yPtr, inp.Y.length, mPtr, hp] ∧
      hp + 2 ≤ v ∧ v ≤ hp + bud ∧
      IsRocTryApexResult inp.h inp.p inp.J inp.Y tag u⌝ *
    Assn.list jPtr inp.J.encode *
    Assn.list yPtr inp.Y *
    Assn.list mPtr inp.M.encode *
    (hp ↦ tag) * (hp + 1 ↦ u) *
    Assn.block (hp + 2) (v - (hp + 2)) *
    Assn.free v inp.r

private lemma rocTryApex_budget_bounds {C_ag : ℕ × ℕ → ℕ} {h p : ℕ} {J : Graph} {Y : List ℕ}
    {M : MinorModel} (_hJ : J.IsValid) :
    let U := Finset.range J.n \ Y.toFinset
    let J_off := inducedSubgraph J U
    let q := apexGridOrder h p
    let bud := rocTryApexBud C_ag h p J.size Y.length M.encode.length
    let setupSp := rocTryApexSetupSp J Y q
    let agBud := C_ag (h, p) * (J_off.size + 1)
    2 + setupSp + agBud + 1 ≤ bud ∧
    ((Wram.inducedSubgraphCost J.n J.m + 20 * J.n + 25 * Y.length + (2 + 2 * J.n + 3 * J.m) + 120) +
     (90 * M.encode.length + 100 * (q * q + 1) + 25 * J_off.n + 30 * J_off.m + 290) + 160) +
    agBud + 200 ≤ bud := by
  intro U J_off q bud setupSp agBud
  have hJn_le : J_off.n ≤ J.n := Wram.subOrigV_length_le J.n _
  have hJm_le : J_off.m ≤ J.m := by
    rw [show J_off.m = (rocIndOrigE J U).length from Wram.subGraph_m J _ _]
    exact Wram.subOrigE_length_le J _
  have hsz_le : J_off.size ≤ J.size := by unfold Graph.size; wr_omega
  have hag_le : agBud ≤ C_ag (h, p) * (J.size + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right hsz_le 1)
  have hJsz : J.size = J.n + J.m := rfl
  have hJoff_n : (inducedSubgraph J (Finset.range J.n \ Y.toFinset)).n = J_off.n := rfl
  constructor
  · dsimp only [bud, rocTryApexBud, setupSp, rocTryApexSetupSp, rocOffGraphSp, rocMapOffSp, q]
    wr_omega
  · dsimp only [bud, rocTryApexBud, Wram.inducedSubgraphCost, q]
    wr_omega

/-- Opaque wrapper for `apexGridOrder` in `rocBagTryApex_meets` so `sep_step` never unfolds it. -/
@[irreducible] private def rocAgOrderOp (h p : ℕ) : ℕ := apexGridOrder h p

private lemma rocAgOrderOp_eq (h p : ℕ) : rocAgOrderOp h p = apexGridOrder h p := by
  unfold rocAgOrderOp; rfl

/-- Opaque budget wrapper for `apexGridSpec` so `sep_step` never unfolds `C_ag` or `J_off.size`. -/
@[irreducible] private def rocAgBudOp (C_ag : ℕ × ℕ → ℕ) (h p Gsize : ℕ) : ℕ :=
  C_ag (h, p) * (Gsize + 1)

private lemma rocAgBudOp_eq (C_ag : ℕ × ℕ → ℕ) (h p Gsize : ℕ) :
    rocAgBudOp C_ag h p Gsize = C_ag (h, p) * (Gsize + 1) := by
  unfold rocAgBudOp; rfl

/-- Opaque wrapper for `apexGridSpec` using `rocAgOrderOp` and `rocAgBudOp`. -/
private def rocApexGridOpaqueSpec (w : ℕ) (C_ag : ℕ × ℕ → ℕ) : Spec ApexGridInput where
  pre := fun inp args =>
    let q := rocAgOrderOp inp.h inp.p
    let bud := rocAgBudOp C_ag inp.h inp.p inp.G.size
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ),
    ⌜args = [inp.h, inp.p, gAddr, brOff, brVerts, clEdges, hp] ∧
      inp.G.IsValid ∧
      inp.M.IsModel (apexGrid q) inp.G ∧
      (∀ y < q * q + 1, (inp.M.branch.getD y []).Nodup) ∧
      gAddr + inp.G.encode.length < 2 ^ w ∧
      brOff + (q * q + 2) < 2 ^ w ∧
      brVerts + inp.G.n + 1 < 2 ^ w ∧
      clEdges + (apexGrid q).m + 1 < 2 ^ w ∧
      hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list gAddr inp.G.encode *
    minorModelAssn brOff brVerts clEdges (q * q + 1) inp.M *
    Assn.free hp (bud + inp.r) * $ (bud : ℤ)
  post := fun inp args v =>
    let bud := rocAgBudOp C_ag inp.h inp.p inp.G.size
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (clEdges : ℕ) (hp : ℕ)
      (outPtr : ℕ) (out : List ℕ),
    ⌜args = [inp.h, inp.p, gAddr, brOff, brVerts, clEdges, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + bud ∧
      IsApexGridOutput inp.h inp.p inp.G out⌝ *
    Assn.list gAddr inp.G.encode *
    minorModelAssn brOff brVerts clEdges (rocAgOrderOp inp.h inp.p * rocAgOrderOp inp.h inp.p + 1) inp.M *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v inp.r

private theorem rocApexGrid_meets_opaque {w : ℕ} {prog : Program} {f : ℕ}
    {C_ag : ℕ × ℕ → ℕ}
    (h : Meets w prog f (apexGridSpec w C_ag)) :
    Meets w prog f (rocApexGridOpaqueSpec w C_ag) := by
  obtain ⟨body, hbody, htri⟩ := h
  refine ⟨body, hbody, fun inp args => ?_⟩
  refine Tri.mono_post (Tri.mono_pre (htri inp args) (fun ρ => ?_)) (fun v ρ => ?_)
  · simp only [rocApexGridOpaqueSpec, apexGridSpec, rocAgOrderOp_eq, rocAgBudOp_eq]
    exact le_rfl
  · simp only [rocApexGridOpaqueSpec, apexGridSpec, rocAgOrderOp_eq, rocAgBudOp_eq]
    exact le_rfl

/-- Collapse the `[pCur2, endHp)` region returned by `apexGridP` into a single block. -/
private lemma rocTryApex_ag_blk {pCur2 outPtr endHp hd : ℕ} {tl : List ℕ}
    (hagLo : pCur2 + 2 ≤ outPtr) (hagHi : outPtr + (hd :: tl).length ≤ endHp) :
    (pCur2 ↦ outPtr) * ((pCur2 + 1) ↦ (hd :: tl).length) *
      Assn.block (pCur2 + 2) (outPtr - (pCur2 + 2)) *
      (outPtr ↦ hd) * Assn.list (outPtr + 1) tl *
      Assn.block (outPtr + (hd :: tl).length) (endHp - (outPtr + (hd :: tl).length)) ≤
    Assn.block pCur2 (endHp - pCur2) := by
  have h2 : (pCur2 ↦ outPtr) * ((pCur2 + 1) ↦ (hd :: tl).length) ≤ Assn.block pCur2 2 := by
    have hlist : (pCur2 ↦ outPtr) * ((pCur2 + 1) ↦ (hd :: tl).length) =
        Assn.list pCur2 [outPtr, (hd :: tl).length] := by
      simp only [Assn.list_cons, Assn.list_nil, mul_one]
    rw [hlist]
    exact list_le_block_of_len rfl
  have ho : (outPtr ↦ hd) * Assn.list (outPtr + 1) tl ≤ Assn.block outPtr (hd :: tl).length := by
    rw [← Assn.list_cons]; exact list_le_block_of_len rfl
  calc _ = ((pCur2 ↦ outPtr) * ((pCur2 + 1) ↦ (hd :: tl).length)) *
        Assn.block (pCur2 + 2) (outPtr - (pCur2 + 2)) *
        ((outPtr ↦ hd) * Assn.list (outPtr + 1) tl) *
        Assn.block (outPtr + (hd :: tl).length) (endHp - (outPtr + (hd :: tl).length)) := by ac_rfl
    _ ≤ Assn.block pCur2 2 *
        Assn.block (pCur2 + 2) (outPtr - (pCur2 + 2)) *
        Assn.block outPtr (hd :: tl).length *
        Assn.block (outPtr + (hd :: tl).length) (endHp - (outPtr + (hd :: tl).length)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h2 le_rfl) ho) le_rfl
    _ = Assn.block pCur2 (endHp - pCur2) := by
        rw [block_chain rfl rfl, block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]
        congr 1; wr_omega

/-- Collapse the `[metaPtr, pCur2)` region produced by `rocBagTryApexSetup` into a single block. -/
private lemma rocTryApex_setup_blk {metaPtr q : ℕ} {J : Graph} {Y : List ℕ} {M : MinorModel}
    (hJ : J.IsValid) (hM : M.IsModel (apexGrid q) J)
    (hMdisj : ∀ x < (apexGrid q).n, Disjoint (M.branchSet x) (Y.toFinset : Set ℕ)) :
    let U := Finset.range J.n \ Y.toFinset
    let J_off := inducedSubgraph J U
    let origV := inducedOrigV J U
    let M' := rocMappedModel J U M
    let k := q * q + 1
    let cur0 := metaPtr + 5
    let pJOff := cur0 + J.n
    let pOv := pJOff + 1 + 1 + (J.m + J.m)
    let pCur1 := cur0 + rocOffGraphSp J
    let pBrOff := pCur1 + J.n + J.m + J_off.n
    let pBrVerts := pBrOff + k + 1
    let pClEdges := pBrVerts + J_off.n + 1
    Assn.list metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] *
      Assn.list pJOff J_off.encode *
      Assn.list pOv origV *
      minorModelAssn pBrOff pBrVerts pClEdges k M' *
      rocTryApexSetupPad metaPtr q J Y M ≤
    Assn.block metaPtr (rocTryApexSetupSp J Y q) := by
  intro U J_off origV M' k cur0 pJOff pOv pCur1 pBrOff pBrVerts pClEdges
  wr_set origE := rocIndOrigE J U
  have hJn_le : J_off.n ≤ J.n := Wram.subOrigV_length_le J.n _
  have hJm_le : J_off.m ≤ J.m := by
    rw [show J_off.m = origE.length from Wram.subGraph_m J _ _]
    exact Wram.subOrigE_length_le J _
  have hMU : ∀ x < (apexGrid q).n, ∀ v ∈ M.branchSet x, v ∈ U := fun x hx v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hM.2.2.1 x hx v hv),
      fun hvY => Set.disjoint_left.mp (hMdisj x hx) hv hvY⟩
  have hM'_mod := rocMappedModel_isModel (apexGrid_isValid q) hJ hM hMU
  have htot_le : (targets k fun i => M'.branch.getD i []).length ≤ J_off.n + 1 :=
    (rocMappedModel_targets_length_le (apexGrid_isValid q) hJ hM hMU).trans (Nat.le_succ _)
  have heLen : M'.edge.length = 2 * (q * (q - 1)) + q * q := by
    rw [hM'_mod.2.1, apexGrid_m_eq, grid_m_eq]
  have hmeta : Assn.list metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] ≤ Assn.block metaPtr 5 :=
    list_le_block_of_len rfl
  have hoff_blk : Assn.block cur0 J.n *
      (Assn.list pJOff J_off.encode *
        Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
        Assn.list pOv origV *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
        Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n) ≤
      Assn.block cur0 (rocOffGraphSp J) := by
    have hsub := roc_subGraphAssn_le_block pJOff J.n J.m J_off origV origE hJn_le
      (by rw [show origE.length = J_off.m from (Wram.subGraph_m J _ _).symm]; exact hJm_le) hJm_le
    have hre : Assn.list pJOff J_off.encode *
        Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
        Assn.list pOv origV *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
        Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
        Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n ≤
        Assn.block pJOff (2 + 2 * J.n + 3 * J.m) := by
      rw [Wram.list_encode_eq pJOff J_off]
      dsimp only [pOv]
      exact le_trans (le_of_eq (by ac_rfl)) hsub
    calc _ ≤ Assn.block cur0 J.n * Assn.block pJOff (2 + 2 * J.n + 3 * J.m) :=
        Assn.mul_le_mul_of_le le_rfl hre
      _ = Assn.block cur0 (rocOffGraphSp J) := by
        dsimp only [pJOff, rocOffGraphSp]; exact block_chain rfl rfl
  have hmap_blk : Assn.block pCur1 (J.n + J.m + J_off.n) *
      (minorModelAssn pBrOff pBrVerts pClEdges k M' *
        Assn.free (pBrVerts + (targets k fun i => M'.branch.getD i []).length)
          (J_off.n + 1 - (targets k fun i => M'.branch.getD i []).length)) ≤
      Assn.block pCur1 (rocMapOffSp J J_off q) := by
    calc _ ≤ Assn.block pCur1 (J.n + J.m + J_off.n) *
          (Assn.block pBrOff (k + 1) * Assn.block pBrVerts (J_off.n + 1) *
            Assn.block pClEdges (2 * (q * (q - 1)) + q * q)) :=
          Assn.mul_le_mul_of_le le_rfl (minorModelAssn_le_blocks htot_le heLen)
      _ = Assn.block pCur1 (rocMapOffSp J J_off q) := by
          dsimp only [pClEdges, pBrVerts, pBrOff, rocMapOffSp, k]
          rw [← mul_assoc, ← mul_assoc, block_chain (by wr_omega) rfl,
            block_chain (by wr_omega) rfl, block_chain (by wr_omega) rfl]
  have hrearr : Assn.list metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] *
      Assn.list pJOff J_off.encode *
      Assn.list pOv origV *
      minorModelAssn pBrOff pBrVerts pClEdges k M' *
      rocTryApexSetupPad metaPtr q J Y M =
      Assn.list metaPtr [pJOff, pOv, pBrOff, pBrVerts, pClEdges] *
      (Assn.block cur0 J.n *
        (Assn.list pJOff J_off.encode *
          Assn.block (pJOff + 1 + 1 + (J_off.m + J_off.m)) (J.m + J.m - (J_off.m + J_off.m)) *
          Assn.list pOv origV *
          Assn.block (pJOff + 1 + 1 + (J.m + J.m) + origV.length) (J.n - origV.length) *
          Assn.list (pJOff + 1 + 1 + (J.m + J.m) + J.n) origE *
          Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + origE.length) (J.m - origE.length) *
          Assn.block (pJOff + 1 + 1 + (J.m + J.m) + J.n + J.m) J.n)) *
      (Assn.block pCur1 (J.n + J.m + J_off.n) *
        (minorModelAssn pBrOff pBrVerts pClEdges k M' *
          Assn.free (pBrVerts + (targets k fun i => M'.branch.getD i []).length)
            (J_off.n + 1 - (targets k fun i => M'.branch.getD i []).length))) := by
    unfold rocTryApexSetupPad
    dsimp only [U, J_off, origV, origE, M', k, cur0, pJOff, pOv, pCur1, pBrOff, pBrVerts, pClEdges]
    ac_rfl
  calc _ = _ := hrearr
    _ ≤ Assn.block metaPtr 5 * Assn.block cur0 (rocOffGraphSp J) *
        Assn.block pCur1 (rocMapOffSp J J_off q) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hmeta hoff_blk) hmap_blk
    _ = Assn.block metaPtr (rocTryApexSetupSp J Y q) := by
        dsimp only [pCur1, cur0, rocTryApexSetupSp]
        rw [block_chain rfl rfl, block_chain (by wr_omega) rfl]

theorem rocBagTryApex_meets {w : ℕ} {prog : Program}
    {f setupP apexGridP : ℕ} {C_ag : ℕ × ℕ → ℕ}
    (hproc : prog.procs[f]? = some (rocBagTryApex setupP apexGridP))
    (hsetup : Meets w prog setupP (rocBagTryApexSetupSpec w))
    (hag : Meets w prog apexGridP (apexGridSpec w C_ag)) :
    Meets w prog f (rocBagTryApexSpec w C_ag) := by
  have hagOp := rocApexGrid_meets_opaque hag
  clear hag
  sep_enter ⟨h, p, J, Y, M, r⟩ with hJ hYlt hM hMdisj hjW hyW hmW hhW hpW hhpW
  rw [← rocAgOrderOp_eq h p] at hM hMdisj ⊢
  wr_set q := rocAgOrderOp h p
  wr_set U := Finset.range J.n \ Y.toFinset
  wr_set J_off := inducedSubgraph J U
  wr_set origV := inducedOrigV J U
  wr_set M' := rocMappedModel J U M
  wr_set k := q * q + 1
  wr_set bud := rocTryApexBudOp C_ag h p J.size Y.length M.encode.length
  wr_set setupSp := rocTryApexSetupSp J Y q
  wr_set agBud := rocAgBudOp C_ag h p J_off.size
  have hsp_le : 2 + setupSp + agBud + 1 ≤ bud := by
    have hb := (rocTryApex_budget_bounds (C_ag := C_ag) (h := h) (p := p) (Y := Y) (M := M) hJ).1
    simpa [bud, rocTryApexBudOp_eq, setupSp, agBud, rocAgBudOp_eq, q, rocAgOrderOp_eq] using hb
  have htm_le :
      ((Wram.inducedSubgraphCost J.n J.m + 20 * J.n + 25 * Y.length + (2 + 2 * J.n + 3 * J.m) + 120) +
       (90 * M.encode.length + 100 * (q * q + 1) + 25 * J_off.n + 30 * J_off.m + 290) + 160) +
      agBud + 200 ≤ bud := by
    have hb := (rocTryApex_budget_bounds (C_ag := C_ag) (h := h) (p := p) (Y := Y) (M := M) hJ).2
    simpa [bud, rocTryApexBudOp_eq, agBud, rocAgBudOp_eq, q, rocAgOrderOp_eq] using hb
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hq2 : 2 ≤ q := by rw [show q = apexGridOrder h p from rocAgOrderOp_eq h p]; exact two_le_apexGridOrder h p
  have hJ_off_val : J_off.IsValid := inducedSubgraph_isValid hJ U
  have hMU : ∀ x < (apexGrid q).n, ∀ v ∈ M.branchSet x, v ∈ U := fun x hx v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hM.2.2.1 x hx v hv),
      fun hvY => Set.disjoint_left.mp (hMdisj x hx) hv hvY⟩
  have hM'_mod : M'.IsModel (apexGrid q) J_off := rocMappedModel_isModel (apexGrid_isValid q) hJ hM hMU
  have hM'_nd : ∀ y < k, (M'.branch.getD y []).Nodup := fun y _ => rocMappedModel_branch_nodup J U M y
  wr_set slack := bud - (2 + setupSp + agBud)
  wr_set pMeta := hp + 2
  wr_set pCur2 := pMeta + setupSp
  have hfree_split : Assn.free hp (bud + r) =
      (hp ↦ 0) * ((hp + 1) ↦ 0) *
      Assn.free pMeta setupSp *
      Assn.free pCur2 (agBud + (slack + r)) := by
    have hsum : bud + r = 2 + (setupSp + (agBud + (slack + r))) := by dsimp only [slack]; wr_omega
    rw [hsum, Assn.free_add', Assn.free_add']
    have h2 : Assn.free hp 2 = (hp ↦ 0) * ((hp + 1) ↦ 0) := by
      rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, Assn.free_succ, Assn.free_succ, Assn.free_zero,
        Nat.add_zero, mul_one]
    rw [h2]
    dsimp only [pMeta, pCur2]
    ac_rfl
  sep_apply hfree_split
  clear hfree_split
  -- Step 1: Call `setupP`
  sep_step -- metaPtr := hp + 2
  have hset_w : pMeta + setupSp < 2 ^ w := by dsimp only [pMeta]; wr_omega
  sep_step from (⟨q, J, Y, M, jPtr, yPtr, mPtr, pMeta⟩ : RocBagTryApexSetupInput) -- cur2 := setupP(...)
  clear hset_w
  have hcur2_eq : cur2 = pCur2 := by rw [hcur2]
  rw [hcur2_eq] at *
  -- Step 2: Read `[jOffPtr, ov, brOff, brVerts, clEdges]` and call `apexGridP`
  wr_set pCur0 := pMeta + 5
  wr_set pJOff := pCur0 + J.n
  wr_set pOv := pJOff + 1 + 1 + (J.m + J.m)
  wr_set pCur1 := pCur0 + rocOffGraphSp J
  wr_set pBrOff := pCur1 + J.n + J.m + J_off.n
  wr_set pBrVerts := pBrOff + k + 1
  wr_set pClEdges := pBrVerts + J_off.n + 1
  sep_step -- jOffPtr := mem[metaPtr]
  sep_step -- ov := mem[metaPtr + 1]
  sep_step -- brOff := mem[metaPtr + 2]
  sep_step -- brVerts := mem[metaPtr + 3]
  sep_step -- clEdges := mem[metaPtr + 4]
  have hjOff_eq : jOffPtr = pJOff := hjOffPtr
  have hov_eq : ov = pOv := hov
  have hbo_eq : brOff = pBrOff := hbrOff
  have hbv_eq : brVerts = pBrVerts := hbrVerts
  have hce_eq : clEdges = pClEdges := hclEdges
  rw [hjOff_eq, hov_eq, hbo_eq, hbv_eq, hce_eq] at *
  have hJoff_n : (inducedSubgraph J (Finset.range J.n \ Y.toFinset)).n = J_off.n := rfl
  have hJOff_enc_w : pJOff + J_off.encode.length < 2 ^ w := by
    have hlen : J_off.encode.length = 2 + 2 * J_off.m := by
      simp [Graph.encode, encPairs, Graph.m]; wr_omega
    have hJm_le : J_off.m ≤ J.m := by
      rw [show J_off.m = (rocIndOrigE J U).length from Wram.subGraph_m J _ _]
      exact Wram.subOrigE_length_le J _
    dsimp only [pJOff, pCur0, pMeta, setupSp, rocTryApexSetupSp, rocOffGraphSp] at *; wr_omega
  have hbo_w : pBrOff + (q * q + 2) < 2 ^ w := by
    dsimp only [pBrOff, pCur1, pCur0, pMeta, setupSp, rocTryApexSetupSp, rocOffGraphSp, rocMapOffSp, k] at *; wr_omega
  have hbv_w : pBrVerts + J_off.n + 1 < 2 ^ w := by
    dsimp only [pBrVerts, pBrOff, pCur1, pCur0, pMeta, setupSp, rocTryApexSetupSp, rocOffGraphSp, rocMapOffSp, k] at *; wr_omega
  have hce_w : pClEdges + (apexGrid q).m + 1 < 2 ^ w := by
    rw [apexGrid_m_eq, grid_m_eq]
    dsimp only [pClEdges, pBrVerts, pBrOff, pCur1, pCur0, pMeta, setupSp, rocTryApexSetupSp, rocOffGraphSp, rocMapOffSp, k] at *
    wr_omega
  have hag_w : pCur2 + agBud + (slack + r) < 2 ^ w := by
    dsimp only [pCur2, pMeta, slack]; wr_omega
  sep_step from (⟨h, p, J_off, M', slack + r⟩ : ApexGridInput)
    with hagLo hagHi hendHi hagOut_ok -- endHp := apexGridP(...)
  clear hJOff_enc_w hbo_w hbv_w hce_w hag_w hJoff_n
  -- Step 3: Read `agOut := mem[cur2]` and `tag := mem[agOut]`
  sep_step -- agOut := mem[cur2]
  have hout_ne : out ≠ [] := by
    rcases hagOut_ok with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> simp
  cases hout_eq : out with
  | nil => exact absurd hout_eq hout_ne
  | cons hd tl =>
    rw [hout_eq] at hagHi hagOut_ok
    sep_apply (Assn.list_cons outPtr hd tl)
    sep_step -- tag := mem[agOut]
    have hfree_end : Assn.free endHp (slack + r) ≤ Assn.free endHp r * Assn.gc := by
      rw [show slack + r = r + slack by wr_omega, Assn.free_add']
      exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_list _ _).le_gc
    have hmerge_all : Assn.block pMeta setupSp * Assn.block pCur2 (endHp - pCur2) =
        Assn.block (hp + 2) (endHp - (hp + 2)) := by
      dsimp only [pCur2, pMeta]
      rw [block_chain rfl rfl]; congr 1; wr_omega
    sep_step -- if tag == 0
    · -- Branch `tag == 0`: `(completeGraph h).HasMinor J`
      have hKh : (completeGraph h).HasMinor J := by
        rcases hagOut_ok with ⟨_, hmin⟩ | ⟨_, _, _, hEq⟩
        · exact hasMinor_of_inducedSubgraph (completeGraph_isSimple h) hJ hmin
        · have := congrArg List.head? hEq; simp at this; wr_omega
      sep_step -- mem[hp] := 0
      sep_step -- mem[hp + 1] := 0
      sep_apply (rocTryApex_ag_blk hagLo hagHi)
      sep_apply (rocTryApex_setup_blk hJ hM hMdisj)
      sep_apply hmerge_all
      sep_apply hfree_end
      dsimp only [q]; rw [rocAgOrderOp_eq]
      sep_step -- return endHp
      dsimp only [J_off, U, q, agBud] at htm_le ⊢; rw [← rocAgOrderOp_eq h p]; push_cast; wr_omega
    · -- Branch `tag ≠ 0`: top-apex `u = origV[u0]` in `V(J) \ Y`
      have htop_ex : ∃ uIdx M0, IsTopApexGrid J_off p uIdx M0 ∧ hd = 1 ∧ tl = uIdx :: M0.encode := by
        rcases hagOut_ok with ⟨hEq, _⟩ | ⟨uIdx, M0, htop, hEq⟩
        · have := congrArg List.head? hEq; simp at this; wr_omega
        · exact ⟨uIdx, M0, htop, (List.cons.inj hEq).1, (List.cons.inj hEq).2⟩
      obtain ⟨uIdx, M0, htop0, rfl, rfl⟩ := htop_ex
      have hu0_lt : uIdx < origV.length := htop0.1
      have htl_split : Assn.list (outPtr + 1) (uIdx :: M0.encode) =
          ((outPtr + 1) ↦ uIdx) * Assn.list (outPtr + 1 + 1) M0.encode :=
        Assn.list_cons (outPtr + 1) uIdx M0.encode
      sep_apply htl_split
      sep_step -- u0 := mem[agOut + 1]
      sep_apply htl_split.symm
      clear htl_split
      have hov_u0_w : pOv + uIdx < 2 ^ w := by
        have h1 : origV.length ≤ J.n := Wram.subOrigV_length_le J.n _
        dsimp only [pOv, pJOff, pCur0, pMeta, setupSp, rocTryApexSetupSp, rocOffGraphSp] at *; wr_omega
      sep_step -- u := mem[ov + u0]
      clear hov_u0_w
      wr_set uVal := origV[uIdx]'hu0_lt
      have hu_eq : u = uVal := hu
      have hu_getD : origV.getD uIdx 0 = uVal := List.getD_eq_getElem origV 0 hu0_lt
      obtain ⟨M_J, hu_inU, htop_J, _⟩ := lift_topApexGrid_of_inducedSubgraph hJ htop0
      rw [hu_getD] at hu_inU htop_J
      have hu_lt : uVal < J.n := Finset.mem_range.mp (Finset.mem_sdiff.mp hu_inU).1
      have hu_notY : uVal ∉ Y := fun hmem =>
        (Finset.mem_sdiff.mp hu_inU).2 (List.mem_toFinset.mpr hmem)
      sep_step -- mem[hp] := 1
      sep_step -- mem[hp + 1] := u
      sep_apply (rocTryApex_ag_blk hagLo hagHi)
      sep_apply (rocTryApex_setup_blk hJ hM hMdisj)
      sep_apply hmerge_all
      sep_apply hfree_end
      dsimp only [q]; rw [rocAgOrderOp_eq]
      sep_step -- return endHp
      · dsimp only [J_off, U, q, agBud] at htm_le ⊢; rw [← rocAgOrderOp_eq h p]; push_cast; wr_omega
      · rw [hu_eq]; exact (Or.inr ⟨rfl, hu_lt, hu_notY, M_J, htop_J⟩ : IsRocTryApexResult h p J Y 1 uVal)

/-! ## Section 5: Linkable module `rocBagApexMod` -/

/-- Linkable Word-RAM module exporting `rocBagBuildOffGraph`, `rocBagMapOffModel`,
`rocBagTryApexSetup`, and `rocBagTryApex` (parameterized by the callee name `agEntry` for
`[KPS, Lemma 5.7]`). -/
def rocBagApexMod (agEntry : String) : Module String :=
  ⟨[("rocBagBuildOffGraph", fun idx => rocBagBuildOffGraph (idx "fill") (idx "rocMarkVal") (idx "inducedSubgraph")),
    ("rocBagMapOffModel", fun idx => rocBagMapOffModel (idx "rocBuildNewId") (idx "rocBuildNewEid") (idx "rocUnpackMapModel")),
    ("rocBagTryApexSetup", fun idx => rocBagTryApexSetup (idx "rocBagBuildOffGraph") (idx "rocBagMapOffModel")),
    ("rocBagTryApex", fun idx => rocBagTryApex (idx "rocBagTryApexSetup") (idx agEntry))]⟩

theorem rocBagApexMod_noRand (agEntry : String) : (rocBagApexMod agEntry).NoRand := by
  unfold rocBagApexMod; wram_no_rand

end MinorDecomp
