module

public import MinorDecomp.Dyn.WramRefineDriverMapBags
public import MinorDecomp.Dyn.WramRefineDriverTorsoTD
public import MinorDecomp.Dyn.WramRefinePrefProf
public import MinorDecomp.Dyn.WramLeanShallowInv
public import MinorDecomp.Dyn.WramRefineDriverDfs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The profiles of the prefix, for `refRefine`

The blockage search of `refRefine` starts from the profiles of the nodes of the prefix `W`. The
profile of such a node `x` is the adjacency matrix of the torso of the closure `X` on the bag of
`x` (`ProfRowValid`, `profRowValid_of_inducedAdjMat`). The torso phase (`refTorsoPhase`) has
built the torso as a graph on the indices `0, …, |X| - 1` and a tree decomposition of it with
its edge lookup data. So this phase does two things:

* it writes the bags of `W` in the indices of `X` into a scratch array (`refMapPrefBags`);
* it fills the profile rows of `W` from the lookup data (`refInitPrefProfs`).

The phase is `refPrefPhase`, with the spec `refPrefPhaseSpec`, stated for any lookup data. Its
post says that the row of each node `x` of `W` is the adjacency matrix of the lookup graph on the
mapped bag of `x`. The result used later is `refPrefProf_rowValid`: with the facts of the earlier
stages, this row is a valid profile row in the sense of the search.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section RefPrefPhase

/-! ## The procedure and its specification -/

/-- The prefix phase. Maps the bags of the nodes of `W` (the first `kW` words at `pW`) through
`vToX` into the array at `pCBag`, and fills their profile rows at `pProfFlat` with the lookup data
of `D_s`. The arrays of `D_s` start at `pOutPar`, with capacity `capOut` and stride `BOut`. -/
wram_def refPrefPhase (mapP initP : ℕ)
    (pW, kW, pBagLen, pBag, B, pVToX, pCBag, pOutPar, capOut, BOut, pDep, pTop, pEdges,
     pProfFlat) {
  _a := mapP(pW, kW, pBagLen, pBag, B, pVToX, pCBag)
  pBLOut := pOutPar + capOut + capOut + capOut
  pBagOut := pBLOut + capOut
  _b := initP(pTop, pDep, pBLOut, pBagOut, pEdges, BOut, pBagLen, pCBag, pProfFlat, B, pW, kW)
  return 0
}

/-- The input of the prefix phase: the names `W` of the nodes of the prefix, the bag lengths and
bags of the decomposition (capacity `cap`, stride `B`), the map `vToX` from vertices to the
indices of `X`, and the lookup data of `D_s`: its arrays `out` (capacity `capOut`, stride
`BOut`), the bound `n` on its vertices, the top nodes, the depths, the edge matrices and the
graph `H`. -/
structure RefPrefPhaseIn where
  W : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  vToX : List ℕ
  cap : ℕ
  B : ℕ
  out : RcOutTD
  capOut : ℕ
  BOut : ℕ
  n : ℕ
  topList : List ℕ
  depList : List ℕ
  edgesFlat : List ℕ
  H : SimpleGraph ℕ

/-- The lookup data of the input, in the form of the search. -/
def RefPrefPhaseIn.td (d : RefPrefPhaseIn) : RefLookupTdData :=
  ⟨d.capOut, d.BOut, d.n, d.topList, d.depList, d.out.outBL, d.out.outBag, d.edgesFlat, d.H⟩

/-- The row of node `x` that the prefix phase writes: the adjacency matrix of `H` on the bag of
`x`, mapped through `vToX`. -/
noncomputable def refPrefRow (d : RefPrefPhaseIn) (x : ℕ) : List ℕ :=
  inducedAdjMat d.H (((flatRow d.bagFlat d.B x).take (d.blList.getD x 0)).map
    fun u => d.vToX.getD u 0)

/-- **Specification of `refPrefPhase`.**

* Pre: `W` has no repeats and names nodes below `cap`. Every bag has at most `B` vertices, and
  each vertex of a bag of `W` has an index below `n`. The lookup data is valid and answers every
  pair of vertices below `n` (`TdEdgeLookupOk`). The memory holds the input arrays, the arrays of
  `D_s` (`rcOutArraysAssn`) with the depths, the top nodes and the edge matrices, and two scratch
  blocks: `cap B` words for the mapped bags and `cap B²` words for the profiles.
* Post: the profile array `profF` has `cap B²` words, and the row of each node `x` of `W` starts
  with `refPrefRow d x`. The rest comes back as on entry, and the mapped bags as a block. -/
noncomputable def refPrefPhaseSpec (ws : ℕ) : Spec RefPrefPhaseIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ) (pOutPar : ℕ) (pDep : ℕ)
      (pTop : ℕ) (pEdges : ℕ) (pProfFlat : ℕ),
      ⌜args = [pW, d.W.length, pBagLen, pBag, d.B, pVToX, pCBag, pOutPar, d.capOut, d.BOut, pDep,
          pTop, pEdges, pProfFlat] ∧
        d.W.Nodup ∧ d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        (∀ x ∈ d.W, x < d.cap) ∧ (∀ x < d.cap, d.blList.getD x 0 ≤ d.B) ∧
        (∀ x ∈ d.W, ∀ j < d.blList.getD x 0,
          d.bagFlat.getD (x * d.B + j) 0 < d.vToX.length ∧
          d.vToX.getD (d.bagFlat.getD (x * d.B + j) 0) 0 < d.n) ∧
        RefLookupTdValid ws d.td ∧
        (∀ u < d.n, ∀ v < d.n, TdEdgeLookupOk d.capOut d.BOut d.n d.topList d.depList
          d.out.outBL d.out.outBag d.edgesFlat d.H u v) ∧
        pOutPar + 4 * d.capOut + d.capOut * d.BOut < 2 ^ ws ∧
        2 * (d.cap * d.B) + d.W.length + d.cap + 16 < 2 ^ ws ∧
        d.cap * (d.B * d.B) + d.W.length + d.B * d.B + 32 < 2 ^ ws⌝ *
      Assn.list pW d.W * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pVToX d.vToX * rcOutArraysAssn pOutPar d.capOut d.out *
      Assn.list pDep d.depList * Assn.list pTop d.topList * Assn.list pEdges d.edgesFlat *
      Assn.block pCBag (d.cap * d.B) * Assn.block pProfFlat (d.cap * (d.B * d.B))
  post := fun d args r =>
    ⨆ (pW : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pVToX : ℕ) (pCBag : ℕ) (pOutPar : ℕ) (pDep : ℕ)
      (pTop : ℕ) (pEdges : ℕ) (pProfFlat : ℕ) (profF : List ℕ),
      ⌜args = [pW, d.W.length, pBagLen, pBag, d.B, pVToX, pCBag, pOutPar, d.capOut, d.BOut, pDep,
          pTop, pEdges, pProfFlat] ∧ r = 0 ∧
        profF.length = d.cap * (d.B * d.B) ∧
        ∀ x ∈ d.W, (flatRow profF (d.B * d.B) x).take (d.blList.getD x 0 * d.blList.getD x 0) =
          refPrefRow d x⌝ *
      Assn.list pW d.W * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pVToX d.vToX * rcOutArraysAssn pOutPar d.capOut d.out *
      Assn.list pDep d.depList * Assn.list pTop d.topList * Assn.list pEdges d.edgesFlat *
      Assn.block pCBag (d.cap * d.B) * Assn.list pProfFlat profF

/-! ## The proof -/

/-- The mapped bags meet the pre of `refInitPrefProfs`: each vertex of the mapped row of a node of
`W` is below `n`, so the lookup data answers every pair of them. -/
lemma refPrefPhase_lookupOk {d : RefPrefPhaseIn}
    (hbagL : d.bagFlat.length = d.cap * d.B) (hWlt : ∀ x ∈ d.W, x < d.cap)
    (hbl : ∀ x < d.cap, d.blList.getD x 0 ≤ d.B)
    (hmapB : ∀ x ∈ d.W, ∀ j < d.blList.getD x 0,
      d.bagFlat.getD (x * d.B + j) 0 < d.vToX.length ∧
      d.vToX.getD (d.bagFlat.getD (x * d.B + j) 0) 0 < d.n)
    (hok : ∀ u < d.n, ∀ v < d.n, TdEdgeLookupOk d.capOut d.BOut d.n d.topList d.depList
      d.out.outBL d.out.outBag d.edgesFlat d.H u v)
    {cb0 : List ℕ} (hcb0 : cb0.length = d.cap * d.B) :
    ∀ i < d.W.length,
      let x := d.W.getD i 0
      let bs := (flatRow (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.B
        x).take (d.blList.getD x 0)
      ∀ u ∈ bs, ∀ v ∈ bs,
        TdEdgeLookupOk d.td.cap d.td.B d.td.n d.td.topList d.td.depList d.td.blList
          d.td.bagFlat d.td.edgesFlat d.td.H u v := by
  intro i hi
  dsimp only
  have hxW : d.W.getD i 0 ∈ d.W := by
    rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem hi
  rw [refMapPrefModel_row hbagL hcb0 hxW (hWlt _ hxW) (hbl _ (hWlt _ hxW))]
  have hlt : ∀ u ∈ ((flatRow d.bagFlat d.B (d.W.getD i 0)).take
      (d.blList.getD (d.W.getD i 0) 0)).map (fun u => d.vToX.getD u 0), u < d.n := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hrow : d.W.getD i 0 * d.B + d.B ≤ d.bagFlat.length := by
      have := Nat.mul_le_mul_right d.B (hWlt _ hxW)
      rw [Nat.succ_mul] at this
      wr_omega
    have hjl : j < d.blList.getD (d.W.getD i 0) 0 := by
      rw [List.length_take] at hj; wr_omega
    have hjB : j < d.B := le_trans hjl (hbl _ (hWlt _ hxW))
    rw [List.getElem_take, refFlatRow_getElem hjB hrow,
      ← List.getD_eq_getElem _ 0 (by wr_omega)]
    exact (hmapB _ hxW j hjl).2
  intro u hu v hv
  exact hok u (hlt u hu) v (hlt v hv)

/-- The rows after `refInitPrefProfs` on the mapped bags are the rows of `refPrefRow`. -/
lemma refPrefPhase_rows {d : RefPrefPhaseIn} (hnd : d.W.Nodup)
    (hbagL : d.bagFlat.length = d.cap * d.B) (hWlt : ∀ x ∈ d.W, x < d.cap)
    (hbl : ∀ x < d.cap, d.blList.getD x 0 ≤ d.B)
    {cb0 prof0 : List ℕ} (hcb0 : cb0.length = d.cap * d.B)
    (hprof0 : prof0.length = d.cap * (d.B * d.B)) :
    ∀ x ∈ d.W,
      (flatRow (initPrefProfsModel d.H d.B d.blList
        (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.W prof0
        d.W.length) (d.B * d.B) x).take (d.blList.getD x 0 * d.blList.getD x 0) =
      refPrefRow d x := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
  have hcbL : (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length).length =
      d.cap * d.B := by rw [refMapPrefModel_length, hcb0]
  have hrow := initPrefProfsModel_row_at d.H d.cap d.B d.blList
    (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.W prof0 hprof0
    (fun i hi => by rw [List.getD_eq_getElem _ 0 hi]; exact hWlt _ (List.getElem_mem hi)) hnd
    hbl hcbL d.W.length le_rfl i hi
  dsimp only at hrow
  rw [List.getD_eq_getElem _ 0 hi, hxi] at hrow
  rw [hrow, refMapPrefModel_row hbagL hcb0 hx (hWlt _ hx) (hbl _ (hWlt _ hx))]
  rfl

/-- The arrays of `D_s` with the depths, the top nodes and the edge matrices hold the lookup data
of the search (`RefLookupTdHeap`) and the three link arrays of `D_s`. -/
lemma refPrefPhase_heap_fold (pOutPar pDep pTop pEdges : ℕ) (d : RefPrefPhaseIn) :
    rcOutArraysAssn pOutPar d.capOut d.out * Assn.list pDep d.depList *
        Assn.list pTop d.topList * Assn.list pEdges d.edgesFlat =
      Assn.list pOutPar d.out.outPar * Assn.list (pOutPar + d.capOut) d.out.outLeft *
        Assn.list (pOutPar + d.capOut + d.capOut) d.out.outRight *
        RefLookupTdHeap pTop pDep (pOutPar + d.capOut + d.capOut + d.capOut)
          (pOutPar + d.capOut + d.capOut + d.capOut + d.capOut) pEdges d.td := by
  rw [rcOutArraysAssn_def, RefLookupTdHeap_def]
  simp only [RefPrefPhaseIn.td]
  ac_rfl

set_option maxHeartbeats 1000000 in
/-- `refPrefPhase` meets `refPrefPhaseSpec`, with the costs of its two calls and a constant. -/
theorem refPrefPhase_meets {ws : ℕ} {prog : Program} {f mapP initP : ℕ} {Km Ki : ℕ}
    (hf : prog.procs[f]? = some (refPrefPhase mapP initP))
    (hmap : Meets ws prog mapP ((refMapPrefBagsSpec ws).withCost fun d _ =>
      Km * (d.W.length * (d.B + 1) + 1)))
    (hinit : Meets ws prog initP ((refInitPrefProfsSpec ws).withCost fun d _ =>
      Ki * (d.pref.length * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 1))) :
    Meets ws prog f ((refPrefPhaseSpec ws).withCost fun d _ =>
      Km * (d.W.length * (d.B + 1) + 1) +
        Ki * (d.W.length * (d.B * (d.B * (d.BOut + 1) + 1) + 1) + 1) + 50) := by
  sep_enter d with hnd hblL hbagL hWlt hbl hmapB hvalid hok hpo hws1 hws2
  sep_apply (refBlock_eq_iSup pCBag (d.cap * d.B))
  rename' l => cb0, h => hcb0
  have hmapB' : ∀ x ∈ d.W, ∀ j < d.blList.getD x 0,
      d.bagFlat.getD (x * d.B + j) 0 < d.vToX.length := fun x hx j hj => (hmapB x hx j hj).1
  have hblW : ∀ x ∈ d.W, d.blList.getD x 0 ≤ d.B := fun x hx => hbl x (hWlt x hx)
  sep_step from (⟨d.W, d.blList, d.bagFlat, d.vToX, cb0, d.cap, d.B⟩ : RefMapPrefIn)
  sep_step -- pBLOut
  sep_step -- pBagOut
  subst hpBagOut hpBLOut
  sep_apply (refPrefPhase_heap_fold pOutPar pDep pTop pEdges d)
  sep_apply (refBlock_eq_iSup pProfFlat (d.cap * (d.B * d.B)))
  rename' l => prof0, h => hprof0
  have hcbL : (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length).length =
      d.cap * d.B := by rw [refMapPrefModel_length, hcb0]
  have hprefLt : ∀ i < d.W.length, d.W.getD i 0 < d.cap := fun i hi => by
    rw [List.getD_eq_getElem _ 0 hi]; exact hWlt _ (List.getElem_mem hi)
  have hok' := refPrefPhase_lookupOk hbagL hWlt hbl hmapB hok hcb0
  have hrows : ∀ x ∈ d.W,
      (flatRow (initPrefProfsModel d.td.H d.B d.blList
        (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.W prof0
        d.W.length) (d.B * d.B) x).take (d.blList.getD x 0 * d.blList.getD x 0) =
      refPrefRow d x := refPrefPhase_rows hnd hbagL hWlt hbl hcb0 hprof0
  sep_step from (⟨d.td, d.cap, d.B, d.blList,
    refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length, prof0, d.W⟩ :
      RefInitPrefProfsIn)
  clear h_5
  sep_apply (refPrefPhase_heap_fold pOutPar pDep pTop pEdges d).symm
  sep_apply (Assn.list_le_block (a := pCBag) hcbL)
  have hTB : Ki * (d.W.length * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 1) =
      Ki * (d.W.length * (d.B * (d.B * (d.BOut + 1) + 1) + 1) + 1) := rfl
  have hpL := initPrefProfsModel_length d.td.H d.cap d.B d.blList
    (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.W prof0 hprof0 hprefLt
    hbl hcbL d.W.length le_rfl
  generalize initPrefProfsModel d.td.H d.B d.blList
    (refMapPrefModel d.W d.blList d.bagFlat d.vToX cb0 d.B d.W.length) d.W prof0
    d.W.length = profF at *
  sep_step -- return 0

/-- The cost of the prefix phase, up to a constant: `O(|W| B² BOut + 1)`. -/
def refPrefPhaseCost (d : RefPrefPhaseIn) : ℕ :=
  d.W.length * (d.B * (d.B * (d.BOut + 1) + 1) + 1) + 1

/-- The cost form of `refPrefPhase_meets`, for callees with the given constants `Km` and `Ki`.
The constant is the same for every word size and program. -/
theorem refPrefPhase_meetsO (Km Ki : ℕ) :
    ∃ K, ∀ {ws : ℕ} {prog : Program} {f mapP initP : ℕ},
      prog.procs[f]? = some (refPrefPhase mapP initP) →
      Meets ws prog mapP ((refMapPrefBagsSpec ws).withCost fun d _ =>
        Km * (d.W.length * (d.B + 1) + 1)) →
      Meets ws prog initP ((refInitPrefProfsSpec ws).withCost fun d _ =>
        Ki * (d.pref.length * (d.B * (d.B * (d.td.B + 1) + 1) + 1) + 1)) →
      Meets ws prog f ((refPrefPhaseSpec ws).withCost fun d _ => K * refPrefPhaseCost d) := by
  refine ⟨Km + Ki + 50, fun hf hKm hKi =>
    (refPrefPhase_meets hf hKm hKi).withCost_mono fun d _ => ?_⟩
  unfold refPrefPhaseCost
  wr_set A := d.W.length * (d.B * (d.B * (d.BOut + 1) + 1) + 1)
  have hB : d.B + 1 ≤ d.B * (d.B * (d.BOut + 1) + 1) + 1 :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by wr_omega)) 1
  have h1 : Km * (d.W.length * (d.B + 1) + 1) ≤ Km * (A + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hB) 1)
  have h2 : 50 ≤ 50 * (A + 1) := by wr_omega
  have hR : (Km + Ki + 50) * (A + 1) = Km * (A + 1) + Ki * (A + 1) + 50 * (A + 1) := by ring
  wr_omega

/-! ## The rows are valid profile rows -/

/-- A vertex `u` of `X` has the index `vToX[u]`, which is below `|X|`, and `xToV` maps this index
back to `u`. -/
lemma refVToX_mem {n : ℕ} {inX xToV vToX : List ℕ} {X : Finset ℕ}
    (hmark : MarkSetRep n inX xToV vToX X) {u : ℕ} (hu : u ∈ X) :
    vToX.getD u 0 < xToV.length ∧ xToV.getD (vToX.getD u 0) 0 = u := by
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem ((hmark.2.2.2.2.2.1 u).mpr hu)
  rw [← hxi, hmark.2.2.2.2.2.2 i hi, List.getD_eq_getElem _ 0 hi]
  exact ⟨hi, rfl⟩

/-- If a graph `H` on the indices of `X` is a copy of `T` through `xToV`, then `vToX` keeps the
adjacency of `T` between vertices of `X`. -/
lemma refVToX_adj {n : ℕ} {inX xToV vToX : List ℕ} {X : Finset ℕ} {H T : SimpleGraph ℕ}
    (hmark : MarkSetRep n inX xToV vToX X)
    (hH : ∀ a < xToV.length, ∀ b < xToV.length,
      H.Adj a b ↔ T.Adj (xToV.getD a 0) (xToV.getD b 0)) :
    ∀ u ∈ X, ∀ v ∈ X, H.Adj (vToX.getD u 0) (vToX.getD v 0) ↔ T.Adj u v := by
  intro u hu v hv
  obtain ⟨hu1, hu2⟩ := refVToX_mem hmark hu
  obtain ⟨hv1, hv2⟩ := refVToX_mem hmark hv
  rw [hH _ hu1 _ hv1, hu2, hv2]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The rows of the prefix are valid profile rows.** Let `x` be a node whose bag lies in `X`,
with its bag length and bag row in the arrays of the input. If `vToX` moves the torso of `X` to
the lookup graph `H`, then a row that starts with `refPrefRow d (nid x)` is a valid profile row
of `x` (`profRowValid_of_inducedAdjMat`, with `refInducedAdjMat_map` for the move). -/
lemma refPrefProf_rowValid {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {nid : V → ℕ} {x : V} {d : RefPrefPhaseIn} {profF : List ℕ}
    (hsub : AT.bag x ⊆ X) (hcard : (AT.bag x).card ≤ d.B)
    (hbl : d.blList.getD (nid x) 0 = (AT.bag x).card)
    (hbag : flatRow d.bagFlat d.B (nid x) = encodeBagRow d.B (AT.bag x))
    (hadj : ∀ u ∈ X, ∀ v ∈ X,
      d.H.Adj (d.vToX.getD u 0) (d.vToX.getD v 0) ↔ (torso G VG X).Adj u v)
    (hrow : (flatRow profF (d.B * d.B) (nid x)).take
        (d.blList.getD (nid x) 0 * d.blList.getD (nid x) 0) = refPrefRow d (nid x)) :
    ProfRowValid G VG X AT d.B profF nid x := by
  apply profRowValid_of_inducedAdjMat hsub
  rw [← hbl, hrow, refPrefRow, hbag, hbl, encodeBagRow_take_card hcard]
  exact refInducedAdjMat_map fun u hu v hv =>
    hadj u (hsub ((Finset.mem_sort _).mp hu)) v (hsub ((Finset.mem_sort _).mp hv))

end RefPrefPhase

end MinorDecomp.Dyn
