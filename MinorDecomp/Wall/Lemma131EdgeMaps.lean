module

public import MinorDecomp.Wall.Lemma131Math
public import WordRAM.Sep.Spec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Edge-Index Translation Maps for Lemma 13.1

Implements and verifies two linear-time Word-RAM procedures that build the exact edge-index
translation arrays between `G`, `G_del = deleteVertsGraph G Z`, and `B_Z.compassGraph` for
**Lemma 13.1** (`lem:wall-state`, Section 13):

1. `buildDelEdgeToG`: scans `G.encode` against the apex deletion mask `mz` and writes the monotone
   array `delEdgeToG G Z` mapping each surviving edge of `G_del` to its original edge index in `G`.
2. `buildCompEdgeMaps`: composes `inducedOrigE G_del M_comp` with `delEdgeToG G Z` to build both
   the forward compass-to-`G` array `compEdgeToG G Z M_comp` and its inverse lookup table
   `gEdgeToComp` on `0 .. G.m - 1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

private lemma list_set_prefix_eq {D pref : List ℕ} {v : ℕ} (hlt : pref.length < D.length) :
    (pref ++ D.drop pref.length).set pref.length v =
      (pref ++ [v]) ++ D.drop (pref.length + 1) := by
  rw [List.set_append, ite_eq_right (by wr_omega), Nat.sub_self, List.append_assoc, List.singleton_append]
  congr 1
  rw [← List.cons_getElem_drop_succ (h := hlt), List.set_cons_zero]

/-! ## 1. `buildDelEdgeToG`: `G.encode` + `mz` → `delEdgeToG G Z` -/

/-- Prefix of `delEdgeToG G Z` over the first `k` edges `0 .. k - 1` of `G`. -/
def delEdgeToGPrefix (G : Graph) (Z : Finset ℕ) (k : ℕ) : List ℕ :=
  (List.range k).filter fun j =>
    !(decide ((G.edges.getD j (0, 0)).1 ∈ Z) || decide ((G.edges.getD j (0, 0)).2 ∈ Z))

lemma delEdgeToGPrefix_full (G : Graph) (Z : Finset ℕ) :
    delEdgeToGPrefix G Z G.m = delEdgeToG G Z := rfl

lemma delEdgeToGPrefix_length_le (G : Graph) (Z : Finset ℕ) (k : ℕ) :
    (delEdgeToGPrefix G Z k).length ≤ k := by
  calc (delEdgeToGPrefix G Z k).length ≤ (List.range k).length := List.length_filter_le _ _
    _ = k := List.length_range

private lemma flatMap_pair_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, ih]; wr_omega

lemma graph_encode_edges_getElem (G : Graph) (j : ℕ) (hj : j < G.m) :
    G.encode.length = 2 + 2 * G.m ∧
    G.encode[1]'(by simp [Graph.encode, encPairs]) = G.m ∧
    G.encode[2 + 2 * j]'(by
      have hfm := flatMap_pair_length G.edges
      have hm : G.m = G.edges.length := rfl
      simp [Graph.encode, encPairs, hfm]; wr_omega) = (G.edges[j]'hj).1 ∧
    G.encode[2 + 2 * j + 1]'(by
      have hfm := flatMap_pair_length G.edges
      have hm : G.m = G.edges.length := rfl
      simp [Graph.encode, encPairs, hfm]; wr_omega) = (G.edges[j]'hj).2 := by
  have hfm_len := flatMap_pair_length
  have hfm_get : ∀ (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun p => [p.1, p.2])[2 * i]'(by rw [hfm_len]; wr_omega) = (l[i]'hi).1 ∧
      (l.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by rw [hfm_len]; wr_omega) = (l[i]'hi).2 := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a as ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ k =>
        have hk : k < as.length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨h1, h2⟩ := ih k hk
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have he : 2 * (k + 1) = (2 * k + 1) + 1 := by wr_omega
        constructor
        · simp only [he, List.getElem_cons_succ]; exact h1
        · simp only [he, List.getElem_cons_succ]; exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Graph.encode, encPairs, hfm_len, Graph.m]; wr_omega
  · simp [Graph.encode, encPairs, Graph.m]
  · simp only [Graph.encode, encPairs]
    have he : 2 + 2 * j = (2 * j + 1) + 1 := by wr_omega
    simp only [he, List.getElem_cons_succ]
    exact (hfm_get G.edges j hj).1
  · simp only [Graph.encode, encPairs]
    have he : 2 + 2 * j + 1 = (2 * j + 1 + 1) + 1 := by wr_omega
    simp only [he, List.getElem_cons_succ]
    exact (hfm_get G.edges j hj).2

/-- Word-RAM procedure `buildDelEdgeToG`: scans `G.encode` with deletion mask `mz` and writes
`delEdgeToG G Z` into `out`, returning its length. -/
wram_def buildDelEdgeToG (gPtr, mzPtr, outPtr) {
  m := mem[gPtr + 1]
  cnt := 0
  for j in 0 .. m {
    base := 2 * j + 2
    u := mem[gPtr + base]
    v := mem[gPtr + base + 1]
    mu := mem[mzPtr + u]
    if mu == 0 {
      mv := mem[mzPtr + v]
      if mv == 0 {
        mem[outPtr + cnt] := j
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- Specification of `buildDelEdgeToG`. -/
def buildDelEdgeToGSpec (w : ℕ) : Spec (Graph × Finset ℕ × List ℕ × ℕ) where
  pre := fun (G, Z, mz, cap) args =>
    ⨆ (pG : ℕ) (pMz : ℕ) (pOut : ℕ),
      ⌜args = [pG, pMz, pOut] ∧
        G.IsValid ∧
        mz.length = G.n ∧
        (∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) ∧
        G.m ≤ cap ∧
        pG + G.encode.length < 2 ^ w ∧
        pMz + G.n < 2 ^ w ∧
        pOut + cap < 2 ^ w⌝ *
      Assn.list pG G.encode * Assn.list pMz mz * Assn.free pOut cap
  post := fun (G, Z, mz, cap) args ret =>
    let res := delEdgeToG G Z
    ⨆ (pG : ℕ) (pMz : ℕ) (pOut : ℕ),
      ⌜args = [pG, pMz, pOut] ∧ ret = res.length⌝ *
      Assn.list pG G.encode * Assn.list pMz mz *
      Assn.list pOut res * Assn.free (pOut + res.length) (cap - res.length)

/-- Explicit linear step bound for `buildDelEdgeToG`. -/
def buildDelEdgeToGCost (m : ℕ) : ℕ := 80 * m + 40

theorem buildDelEdgeToG_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some buildDelEdgeToG) :
    Meets w p f ((buildDelEdgeToGSpec w).withCost fun x _ => buildDelEdgeToGCost x.1.m) := by
  sep_enter ⟨G, Z, mz, cap⟩ with hG hmzl hmz hcap hpG hpMz hpOut
  dsimp only [buildDelEdgeToGCost]
  let D := List.replicate cap 0
  have hDlen : D.length = cap := List.length_replicate
  have hGenc_len : G.encode.length = 2 + 2 * G.m := by
    have hfm := flatMap_pair_length G.edges
    simp [Graph.encode, encPairs, Graph.m, hfm]; wr_omega
  have hGm_get : G.encode[1]'(by wr_omega) = G.m := by simp [Graph.encode, encPairs, Graph.m]
  have hfree0 : Assn.free pOut cap = Assn.list pOut (delEdgeToGPrefix G Z 0 ++ D.drop (delEdgeToGPrefix G Z 0).length) := by
    simp [Assn.free, delEdgeToGPrefix, D]
  sep_apply hfree0
  sep_step; try subst m; rw [hGm_get]
  sep_step -- cnt := 0
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[pG, pMz, pOut, G.m, (delEdgeToGPrefix G Z j).length, j, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
     j ≤ G.m,
     65 * (G.m - j) + 15,
     [Assn.list pG G.encode, Assn.list pMz mz,
      Assn.list pOut (delEdgeToGPrefix G Z j ++ D.drop (delEdgeToGPrefix G Z j).length)]⟩) with st
  · have hj : j < G.m := by wr_omega
    obtain ⟨_, _, hu_get, hv_get⟩ := graph_encode_edges_getElem G j hj
    have hG_uv := hG (G.edges[j]'hj) (List.getElem_mem hj)
    have hle_j : (delEdgeToGPrefix G Z j).length ≤ j := delEdgeToGPrefix_length_le G Z j
    have hcur_len : (delEdgeToGPrefix G Z j ++ D.drop (delEdgeToGPrefix G Z j).length).length = cap := by
      simp [hDlen]; wr_omega
    have hu_eq : G.encode[2 * j + 2]'(by wr_omega) = (G.edges[j]'hj).1 := by
      convert hu_get using 2; wr_omega
    have hv_eq : G.encode[2 * j + 2 + 1]'(by wr_omega) = (G.edges[j]'hj).2 := by
      convert hv_get using 2; wr_omega
    have hmu_get : mz[(G.edges[j]'hj).1]'(by wr_omega) = mz.getD (G.edges[j]'hj).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmv_get : mz[(G.edges[j]'hj).2]'(by wr_omega) = mz.getD (G.edges[j]'hj).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hgetD_j : G.edges.getD j (0, 0) = G.edges[j]'hj := List.getD_eq_getElem _ _ hj
    sep_step; subst base -- base := 2 * j + 2
    sep_step; subst u; rw [hu_eq] -- u := mem[gPtr + base]
    sep_step; subst v; rw [hv_eq] -- v := mem[gPtr + base + 1]
    sep_step; subst mu -- mu := mem[mzPtr + u]
    sep_step -- if mu == 0
    · rw [hmu_get] at hcond
      have hu_notZ : (G.edges[j]'hj).1 ∉ Z := fun hmem => ((hmz _ hG_uv.1).mpr hmem) hcond
      sep_step; subst mv -- mv := mem[mzPtr + v]
      sep_step -- if mv == 0
      · rw [hmv_get] at hcond_1
        have hv_notZ : (G.edges[j]'hj).2 ∉ Z := fun hmem => ((hmz _ hG_uv.2).mpr hmem) hcond_1
        have hstep : delEdgeToGPrefix G Z (j + 1) = delEdgeToGPrefix G Z j ++ [j] := by
          simp only [delEdgeToGPrefix, List.range_succ, List.filter_append, List.filter_cons,
            List.filter_nil, hgetD_j]
          simp [hu_notZ, hv_notZ]
        have hset : (delEdgeToGPrefix G Z j ++ D.drop (delEdgeToGPrefix G Z j).length).set
            (delEdgeToGPrefix G Z j).length j =
            delEdgeToGPrefix G Z (j + 1) ++ D.drop (delEdgeToGPrefix G Z (j + 1)).length := by
          have h1 := list_set_prefix_eq (D := D) (pref := delEdgeToGPrefix G Z j) (v := j)
            (by rw [hDlen]; wr_omega)
          rw [h1, ← hstep]; congr 2; rw [hstep]; simp
        sep_step -- mem[outPtr + cnt] := j
        rw [hset]
        sep_step -- cnt := cnt + 1
      · rw [hmv_get] at hcond_1
        have hv_inZ : (G.edges[j]'hj).2 ∈ Z := (hmz _ hG_uv.2).mp hcond_1
        have hstep : delEdgeToGPrefix G Z (j + 1) = delEdgeToGPrefix G Z j := by
          simp only [delEdgeToGPrefix, List.range_succ, List.filter_append, List.filter_cons,
            List.filter_nil, hgetD_j]
          simp [hv_inZ]
        rw [hstep]; sep_run
    · rw [hmu_get] at hcond
      have hu_inZ : (G.edges[j]'hj).1 ∈ Z := (hmz _ hG_uv.1).mp hcond
      have hstep : delEdgeToGPrefix G Z (j + 1) = delEdgeToGPrefix G Z j := by
        simp only [delEdgeToGPrefix, List.range_succ, List.filter_append, List.filter_cons,
          List.filter_nil, hgetD_j]
        simp [hu_inZ]
      rw [hstep]; sep_run
  · have hsplit : Assn.list pOut (delEdgeToGPrefix G Z G.m ++ D.drop (delEdgeToGPrefix G Z G.m).length) =
        Assn.list pOut (delEdgeToG G Z) *
        Assn.free (pOut + (delEdgeToG G Z).length) (cap - (delEdgeToG G Z).length) := by
      rw [delEdgeToGPrefix_full, Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsplit
    sep_step -- return cnt

/-! ## 2. `buildCompEdgeMaps`: `compEdgeToG` and `gEdgeToComp` -/

/-- Prefix of `compEdgeToG`: the first `k` entries `j ↦ delToG.getD (origE.getD j 0) 0`. -/
def compEdgeToGPrefix (origE delToG : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j => delToG.getD (origE.getD j 0) 0

/-- Inverse edge-lookup table after writing entries `0 .. k - 1` of `compToG` into an all-zero
array of length `mG`. -/
def invEdgeTable (mG : ℕ) (origE delToG : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate mG 0
  | k + 1 => (invEdgeTable mG origE delToG k).set (delToG.getD (origE.getD k 0) 0) k

lemma compEdgeToGPrefix_length (origE delToG : List ℕ) (k : ℕ) :
    (compEdgeToGPrefix origE delToG k).length = k := by
  simp [compEdgeToGPrefix]

lemma compEdgeToGPrefix_full (origE delToG : List ℕ) :
    compEdgeToGPrefix origE delToG origE.length = origE.map (fun d => delToG.getD d 0) := by
  apply List.ext_getElem
  · simp [compEdgeToGPrefix]
  · intro i hi1 hi2
    simp only [compEdgeToGPrefix, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem origE 0 (by simpa [compEdgeToGPrefix] using hi1)]

lemma invEdgeTable_length (mG : ℕ) (origE delToG : List ℕ) (k : ℕ) :
    (invEdgeTable mG origE delToG k).length = mG := by
  induction k with
  | zero => simp [invEdgeTable]
  | succ k ih => simp [invEdgeTable, ih]

/-- For injective `j ↦ delToG.getD (origE.getD j 0) 0` taking values `< mG`, `invEdgeTable` is
an exact left inverse on all `j < k`. -/
lemma invEdgeTable_getD_eq {mG : ℕ} {origE delToG : List ℕ} {k : ℕ}
    (hlt : ∀ j < k, delToG.getD (origE.getD j 0) 0 < mG)
    (hinj : ∀ i < k, ∀ j < k,
      delToG.getD (origE.getD i 0) 0 = delToG.getD (origE.getD j 0) 0 → i = j) :
    ∀ j < k, (invEdgeTable mG origE delToG k).getD (delToG.getD (origE.getD j 0) 0) 0 = j := by
  induction k with
  | zero => intro j hj; wr_omega
  | succ n ih =>
    intro j hj
    have hlt_n : delToG.getD (origE.getD n 0) 0 < mG := hlt n (by wr_omega)
    have hlen_n : (invEdgeTable mG origE delToG n).length = mG := invEdgeTable_length mG origE delToG n
    by_cases hjn : j = n
    · subst hjn
      simp only [invEdgeTable]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_n]; exact hlt_n),
          List.getElem_set_self (by rw [List.length_set, hlen_n]; exact hlt_n)]
    · have hne : delToG.getD (origE.getD n 0) 0 ≠ delToG.getD (origE.getD j 0) 0 :=
        fun heq => hjn (hinj j (by wr_omega) n (by wr_omega) heq.symm)
      have hlt_j : delToG.getD (origE.getD j 0) 0 < mG := hlt j (by wr_omega)
      simp only [invEdgeTable]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_n]; exact hlt_j),
          List.getElem_set_ne hne (by rw [List.length_set, hlen_n]; exact hlt_j),
          ← List.getD_eq_getElem _ _ (by rw [hlen_n]; exact hlt_j)]
      exact ih (fun i hi => hlt i (by wr_omega)) (fun i hi l hl => hinj i (by wr_omega) l (by wr_omega)) j (by wr_omega)

/-- Word-RAM procedure `buildCompEdgeMaps`: fills `compToG[j] = delToG[origE[j]]` and
`gToComp[delToG[origE[j]]] = j` for `j = 0 .. oeLen - 1`. -/
wram_def buildCompEdgeMaps (oePtr, oeLen, delToGPtr, compToGPtr, gToCompPtr) {
  for j in 0 .. oeLen {
    d := mem[oePtr + j]
    eG := mem[delToGPtr + d]
    mem[compToGPtr + j] := eG
    mem[gToCompPtr + eG] := j
  }
  return 0
}

/-- Specification of `buildCompEdgeMaps`. -/
def buildCompEdgeMapsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (origE, delToG, mG) args =>
    ⨆ (pOE : ℕ) (pDTG : ℕ) (pCTG : ℕ) (pGTC : ℕ),
      ⌜args = [pOE, origE.length, pDTG, pCTG, pGTC] ∧
        (∀ j < origE.length, origE.getD j 0 < delToG.length) ∧
        (∀ j < origE.length, delToG.getD (origE.getD j 0) 0 < mG) ∧
        pOE + origE.length < 2 ^ w ∧
        pDTG + delToG.length < 2 ^ w ∧
        pCTG + origE.length < 2 ^ w ∧
        pGTC + mG < 2 ^ w⌝ *
      Assn.list pOE origE * Assn.list pDTG delToG *
      Assn.free pCTG origE.length * Assn.free pGTC mG
  post := fun (origE, delToG, mG) args ret =>
    let ctg := origE.map fun d => delToG.getD d 0
    let gtc := invEdgeTable mG origE delToG origE.length
    ⨆ (pOE : ℕ) (pDTG : ℕ) (pCTG : ℕ) (pGTC : ℕ),
      ⌜args = [pOE, origE.length, pDTG, pCTG, pGTC] ∧ ret = 0⌝ *
      Assn.list pOE origE * Assn.list pDTG delToG *
      Assn.list pCTG ctg * Assn.list pGTC gtc

/-- Explicit linear step bound for `buildCompEdgeMaps`. -/
def buildCompEdgeMapsCost (oeLen : ℕ) : ℕ := 60 * oeLen + 30

theorem buildCompEdgeMaps_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some buildCompEdgeMaps) :
    Meets w p f ((buildCompEdgeMapsSpec w).withCost fun x _ => buildCompEdgeMapsCost x.1.length) := by
  sep_enter ⟨origE, delToG, mG⟩ with hltD hltM hpOE hpDTG hpCTG hpGTC
  dsimp only [buildCompEdgeMapsCost]
  let D := List.replicate origE.length 0
  have hDlen : D.length = origE.length := List.length_replicate
  have hfree1 : Assn.free pCTG origE.length =
      Assn.list pCTG (compEdgeToGPrefix origE delToG 0 ++ D.drop 0) := by
    simp [Assn.free, compEdgeToGPrefix, D]
  have hfree2 : Assn.free pGTC mG = Assn.list pGTC (invEdgeTable mG origE delToG 0) := rfl
  sep_apply hfree1
  sep_apply hfree2
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[pOE, origE.length, pDTG, pCTG, pGTC, j, st.1, st.2],
     j ≤ origE.length,
     45 * (origE.length - j) + 12,
     [Assn.list pOE origE, Assn.list pDTG delToG,
      Assn.list pCTG (compEdgeToGPrefix origE delToG j ++ D.drop j),
      Assn.list pGTC (invEdgeTable mG origE delToG j)]⟩) with st
  · have hj : j < origE.length := by wr_omega
    have hdj : origE.getD j 0 < delToG.length := hltD j hj
    have hej : delToG.getD (origE.getD j 0) 0 < mG := hltM j hj
    have hcur1 : (compEdgeToGPrefix origE delToG j ++ D.drop j).length = origE.length := by
      simp [compEdgeToGPrefix_length, hDlen]; wr_omega
    have hcur2 : (invEdgeTable mG origE delToG j).length = mG := invEdgeTable_length mG origE delToG j
    have hoe_g : origE[j]'hj = origE.getD j 0 := (List.getD_eq_getElem _ _ hj).symm
    have hdtg_g : delToG[origE[j]'hj]'(by rw [hoe_g]; exact hdj) = delToG.getD (origE.getD j 0) 0 := by
      rw [← List.getD_eq_getElem _ _ (by rw [hoe_g]; exact hdj), hoe_g]
    have hset1 : (compEdgeToGPrefix origE delToG j ++ D.drop j).set j (delToG.getD (origE.getD j 0) 0) =
        compEdgeToGPrefix origE delToG (j + 1) ++ D.drop (j + 1) := by
      have h1 := list_set_prefix_eq (D := D) (pref := compEdgeToGPrefix origE delToG j)
        (v := delToG.getD (origE.getD j 0) 0) (by simp [compEdgeToGPrefix_length, hDlen]; wr_omega)
      simp only [compEdgeToGPrefix_length] at h1
      rw [h1]; congr 1
      simp [compEdgeToGPrefix, List.range_succ]
    sep_step -- d := mem[oePtr + j]
    sep_step; subst eG; rw [hdtg_g]
    sep_step; rw [hset1]
    sep_step -- mem[gToCompPtr + eG] := j
  · have hfin : compEdgeToGPrefix origE delToG origE.length ++ D.drop origE.length =
        origE.map (fun d => delToG.getD d 0) := by
      rw [compEdgeToGPrefix_full, show D.drop origE.length = [] by simp [D], List.append_nil]
    rw [hfin]
    sep_step -- return 0

end MinorDecomp.Wall
