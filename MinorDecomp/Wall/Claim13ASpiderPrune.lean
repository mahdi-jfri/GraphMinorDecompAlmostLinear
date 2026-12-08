module

public import MinorDecomp.Wall.Claim13ASpiderCore
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Spider-Forest Coverage & Local-Minimality Pruning (`Claim13ASpiderPrune`)

Implements and verifies the Word-RAM subroutines for testing subwall coverage and pruning a
concrete `SpiderMem` forest to a locally minimal one (`RawForestLocalMin`):
1. `spiderCoversOne` / `spiderIsCovered` / `spiderAllCovered`: coverage queries with optional
   skipped spider `skipJ` or skipped leaf `(skipL, skipR)`.
2. `spiderEraseSpider`: deletes spider `j` via `swapPop`, preserving `SpiderMem` with zero new ray
   slots and decreasing `totalLeaves F` by at least 2.
3. `spiderFindRedundantSpider` / `spiderFindRedundantLeafInRow` / `spiderFindRedundantLeaf`:
   read-only scans locating a redundant spider or redundant leaf of a `≥ 3`-leaf spider.
4. `spiderPruneStep` / `spiderPrune`: iterates spider/leaf erasures until `RawForestLocalMin`
   holds, preserving `RawForestValid`, `SpiderMem`, and `nextSlot + totalLeaves F ≤ potBound`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G

/-! ## 1. Pure Coverage Bridges (`SubwallLabels`, `RowCoversSkip`, `RawForestValid` helpers) -/

/-- Concrete label-array encoding of `k` pairwise-disjoint subwalls `H_sub 0 .. H_sub (k - 1)`:
for `i < k`, `inId[v] = i + 1 ↔ v ∈ (H_sub i).insideVerts`, and
`subId[v] = i + 1 ↔ v ∈ V((H_sub i).graph)`. -/
def SubwallLabels (n k : ℕ) (H_sub : Fin k → GM13.Wall ℕ ℕ) (inId subId : List ℕ) : Prop :=
  inId.length = n ∧ subId.length = n ∧
  (∀ v < n, ∀ i : Fin k, inId.getD v 0 = i.1 + 1 ↔ v ∈ (H_sub i).insideVerts) ∧
  (∀ v < n, ∀ i : Fin k, subId.getD v 0 = i.1 + 1 ↔ v ∈ V((H_sub i).graph))

/-- Array-level coverage of subwall index `i` by row `j` of `leafTbl`, skipping index `sk`. -/
def RowCoversSkip (inId subId leafTbl : List ℕ) (cap j deg sk i : ℕ) : Prop :=
  (∃ q < deg, q ≠ sk ∧ inId.getD (leafTbl.getD (j * cap + q) 0) 0 = i + 1) ∧
  (∃ q < deg, q ≠ sk ∧ subId.getD (leafTbl.getD (j * cap + q) 0) 0 ≠ i + 1)

/-- Forest-level coverage of subwall index `i` under `(skipJ, skipL, skipR)`. -/
def ForestCoversSkip (inId subId leafCnt leafTbl : List ℕ) (cap sc skipJ skipL skipR i : ℕ) : Prop :=
  ∃ j < sc, j ≠ skipJ ∧
    RowCoversSkip inId subId leafTbl cap j (leafCnt.getD j 0)
      (if j = skipL then skipR else leafCnt.getD j 0) i

lemma SpiderMem.rowCoversSkip_noSkip_iff {n k cap maxSlots : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {inId subId : List ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hLab : SubwallLabels n k H_sub inId subId)
    {j : ℕ} (hj : j < F.length) (i : Fin k) :
    RowCoversSkip inId subId leafTbl cap j (leafCnt.getD j 0) (leafCnt.getD j 0) i.1 ↔
      (F[j]'hj).Covers (H_sub i) := by
  have hlc := hMem.leafCnt_eq hj
  constructor
  · rintro ⟨⟨q1, hq1, _, hin1⟩, ⟨q2, hq2, _, hout2⟩⟩
    rw [hlc] at hq1 hq2
    refine ⟨(F[j]'hj).leaves[q1]'hq1, List.getElem_mem hq1,
      (F[j]'hj).leaves[q2]'hq2, List.getElem_mem hq2, ?_, ?_⟩
    · rw [← hMem.leafTbl_eq hj hq1, ← hLab.2.2.1 _ (hMem.leafTbl_lt hj (by wr_omega)) i]; exact hin1
    · rw [← hMem.leafTbl_eq hj hq2, ← hLab.2.2.2 _ (hMem.leafTbl_lt hj (by wr_omega)) i]; exact hout2
  · rintro ⟨v, hv, u, hu, hvin, huout⟩
    rcases List.mem_iff_getElem.mp hv with ⟨q1, hq1, rfl⟩
    rcases List.mem_iff_getElem.mp hu with ⟨q2, hq2, rfl⟩
    refine ⟨⟨q1, by wr_omega, by wr_omega, ?_⟩, ⟨q2, by wr_omega, by wr_omega, ?_⟩⟩
    · rw [hMem.leafTbl_eq hj hq1]
      exact (hLab.2.2.1 _ (by rw [← hMem.leafTbl_eq hj hq1]; exact hMem.leafTbl_lt hj (by wr_omega)) i).mpr hvin
    · rw [hMem.leafTbl_eq hj hq2]
      exact fun heq => huout ((hLab.2.2.2 _ (by rw [← hMem.leafTbl_eq hj hq2]; exact hMem.leafTbl_lt hj (by wr_omega)) i).mp heq)

lemma SpiderMem.rowCoversSkip_skipLeaf_iff {n k cap maxSlots : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {inId subId : List ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hLab : SubwallLabels n k H_sub inId subId)
    {j c r : ℕ} {rs : List (List ℕ)} (hj : j < F.length)
    (hFj : F[j]'hj = RawSpider.many c rs) (hnd : (F[j]'hj).leaves.Nodup) (hr : r < rs.length)
    (i : Fin k) :
    RowCoversSkip inId subId leafTbl cap j (leafCnt.getD j 0) r i.1 ↔
      (∃ v ∈ (F[j]'hj).leaves, ∃ u ∈ (F[j]'hj).leaves,
        v ≠ (rs[r]'hr).getLastD 0 ∧ u ≠ (rs[r]'hr).getLastD 0 ∧
        v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph)) := by
  have hlc := hMem.leafCnt_eq hj
  have hllen : (F[j]'hj).leaves.length = rs.length := by rw [hFj]; simp [RawSpider.leaves]
  have hleaf_r : (F[j]'hj).leaves[r]'(by wr_omega) = (rs[r]'hr).getLastD 0 := by
    simp only [hFj, RawSpider.leaves, List.getElem_map]
  constructor
  · rintro ⟨⟨q1, hq1, hne1, hin1⟩, ⟨q2, hq2, hne2, hout2⟩⟩
    rw [hlc] at hq1 hq2
    refine ⟨(F[j]'hj).leaves[q1]'hq1, List.getElem_mem hq1,
      (F[j]'hj).leaves[q2]'hq2, List.getElem_mem hq2, ?_, ?_, ?_, ?_⟩
    · intro heq; rw [← hleaf_r] at heq; exact hne1 ((List.Nodup.getElem_inj_iff hnd).mp heq)
    · intro heq; rw [← hleaf_r] at heq; exact hne2 ((List.Nodup.getElem_inj_iff hnd).mp heq)
    · rw [← hMem.leafTbl_eq hj hq1, ← hLab.2.2.1 _ (hMem.leafTbl_lt hj (by wr_omega)) i]; exact hin1
    · rw [← hMem.leafTbl_eq hj hq2, ← hLab.2.2.2 _ (hMem.leafTbl_lt hj (by wr_omega)) i]; exact hout2
  · rintro ⟨v, hv, u, hu, hvn, hun, hvin, huout⟩
    rcases List.mem_iff_getElem.mp hv with ⟨q1, hq1, rfl⟩
    rcases List.mem_iff_getElem.mp hu with ⟨q2, hq2, rfl⟩
    have hq1_ne : q1 ≠ r := fun h => hvn (by subst h; exact hleaf_r)
    have hq2_ne : q2 ≠ r := fun h => hun (by subst h; exact hleaf_r)
    refine ⟨⟨q1, by wr_omega, hq1_ne, ?_⟩, ⟨q2, by wr_omega, hq2_ne, ?_⟩⟩
    · rw [hMem.leafTbl_eq hj hq1]
      exact (hLab.2.2.1 _ (by rw [← hMem.leafTbl_eq hj hq1]; exact hMem.leafTbl_lt hj (by wr_omega)) i).mpr hvin
    · rw [hMem.leafTbl_eq hj hq2]
      exact fun heq => huout ((hLab.2.2.2 _ (by rw [← hMem.leafTbl_eq hj hq2]; exact hMem.leafTbl_lt hj (by wr_omega)) i).mp heq)

/-- Every `3`-ray spider in a `RawForestValid` has demoted path length `≤ G_off.n`. -/
lemma rawForestValid_dropRay_demote_le {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {F : List RawSpider}
    (hF : RawForestValid G_off W_V H_sub m F)
    {j c r : ℕ} {rs : List (List ℕ)}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs)
    (hr : r < rs.length) (h3 : rs.length = 3) :
    ((swapPop rs r).getD 0 []).length + (((swapPop rs r).getD 1 []).length - 1) ≤ G_off.n := by
  have hS : (RawSpider.many c rs).Valid G_off W_V := hFj ▸ hF.spiders_valid _ (List.getElem_mem hj)
  have hdrop := (RawSpider.dropRay_spec hS hr).1
  have hlen2 : (swapPop rs r).length = 2 := by rw [swapPop_length]; wr_omega
  simp only [RawSpider.dropRay, hlen2, ↓reduceIte] at hdrop
  rcases hdrop with ⟨hpath, _, _, _⟩
  have hle := nodup_length_le_of_lt hpath.2.1 hpath.2.2.1
  simpa using hle

/-- In `SpiderMem`, every spider has at least `2` leaves. -/
lemma SpiderMem.leaves_ge_two {n k cap maxSlots : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) :
    2 ≤ (F[j]'hj).leaves.length := by
  have hrep := hMem.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L => simp [RawSpider.leaves]
  | many c rs =>
    rw [hFj] at hrep; dsimp only at hrep
    simp [RawSpider.leaves]; wr_omega

/-! ## 2. `spiderCoversOne`, `spiderIsCovered`, `spiderAllCovered` -/

/-- Test whether spider `j` covers subwall `i`, honoring `(skipJ, skipL, skipR)`. -/
wram_def spiderCoversOne (coversSkipP : ℕ)
    (cap, inId, subId, leafCnt, leafTbl, i, j, skipJ, skipL, skipR) {
  if j == skipJ {
    return 0
  } else {
    lc := mem[leafCnt + j]
    if j == skipL {
      c := coversSkipP(inId, subId, leafTbl, j * cap, lc, skipR, i)
      return c
    } else {
      c := coversSkipP(inId, subId, leafTbl, j * cap, lc, lc, i)
      return c
    }
  }
}

def spiderCoversOneCost (cap : ℕ) : ℕ :=
  85 * cap + 115

def spiderCoversOneSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, i, j, skipJ, skipL, skipR) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pLCnt, pLTbl, i, j, skipJ, skipL, skipR] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧ j < F.length ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ i + 1 < 2 ^ w ∧ skipJ < 2 ^ w ∧ skipL < 2 ^ w ∧ skipR < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, inId, subId, _fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, _F, i, j, skipJ, skipL, skipR) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pLCnt, pLTbl, i, j, skipJ, skipL, skipR] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ j ≠ skipJ ∧
          RowCoversSkip inId subId leafTbl cap j (leafCnt.getD j 0)
            (if j = skipL then skipR else leafCnt.getD j 0) i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderCoversOne_meets {w : ℕ} {prog : Program} {f coversSkipP : ℕ}
    (hproc : prog.procs[f]? = some (spiderCoversOne coversSkipP))
    (hcs : Meets w prog coversSkipP ((spiderCoversSkipSpec w).withCost fun (_, _, _, _, _, deg, _, _) _ =>
      85 * deg + 55)) :
    Meets w prog f ((spiderCoversOneSpec w).withCost fun (_, _, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderCoversOneCost cap) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, i, j, skipJ, skipL, skipR⟩ with
    hMem hInLen hSubLen hj hinfit hsubfit hlcfit hltfit hcapfit hifit hskJfit hskLfit hskRfit hw1
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hj_k : j < k := lt_of_lt_of_le hj hMem.sCount_le
  sep_step -- if j == skipJ
  · sep_run
    simp only [spiderCoversOneCost]; wr_omega
  · have hneJ : j ≠ skipJ := hcond
    wr_set lc0 := leafCnt.getD j 0
    have hlc_eq : lc0 = (F[j]'hj).leaves.length := hMem.leafCnt_eq hj
    have hlc_le : lc0 ≤ cap := hMem.leafCnt_le_cap hj
    have hgetLC : leafCnt[j]'(by wr_omega) = lc0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hrow_le : j * cap + lc0 ≤ k * cap := by
      have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hrow_fit : j * cap < 2 ^ w := by wr_omega
    have hlt_n : ∀ q < lc0, leafTbl.getD (j * cap + q) 0 < n := fun q hq =>
      hMem.leafTbl_lt hj (by wr_omega)
    have hcost : 85 * lc0 ≤ 85 * cap := Nat.mul_le_mul_left 85 hlc_le
    sep_step -- lc := mem[leafCnt + j]
    simp only [hgetLC]
    sep_step -- if j == skipL
    · sep_step from (n, inId, subId, leafTbl, j * cap, lc0, skipR, i) with hc01 hciff -- coversSkipP
      sep_run
      · simp only [spiderCoversOneCost]; wr_omega
      · rw [ite_eq_left_iff.mpr (fun h => (h hcond_1).elim)]
        exact ⟨fun h => ⟨hneJ, hciff.mp h⟩, fun ⟨_, h⟩ => hciff.mpr h⟩
    · sep_step from (n, inId, subId, leafTbl, j * cap, lc0, lc0, i) with hc01 hciff -- coversSkipP
      sep_run
      · simp only [spiderCoversOneCost]; wr_omega
      · rw [ite_eq_right_iff.mpr (fun h => (hcond_1 h).elim)]
        exact ⟨fun h => ⟨hneJ, hciff.mp h⟩, fun ⟨_, h⟩ => hciff.mpr h⟩

/-- Test whether any spider covers subwall `i`, honoring `(skipJ, skipL, skipR)`. -/
wram_def spiderIsCovered (covOneP : ℕ)
    (cap, inId, subId, fMeta, leafCnt, leafTbl, i, skipJ, skipL, skipR) {
  sc := mem[fMeta + 0]
  cov := 0
  c := 0
  for j in 0 .. sc {
    c := covOneP(cap, inId, subId, leafCnt, leafTbl, i, j, skipJ, skipL, skipR)
    if c {
      cov := 1
    }
  }
  return cov
}

def spiderIsCoveredCost (k cap : ℕ) : ℕ :=
  k * (spiderCoversOneCost cap + 45) + 45

def spiderIsCoveredSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, i, skipJ, skipL, skipR) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, i, skipJ, skipL, skipR] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pMeta + 2 < 2 ^ w ∧
        pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ i + 1 < 2 ^ w ∧ skipJ < 2 ^ w ∧ skipL < 2 ^ w ∧ skipR < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, inId, subId, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, i, skipJ, skipL, skipR) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, i, skipJ, skipL, skipR] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ ForestCoversSkip inId subId leafCnt leafTbl cap F.length skipJ skipL skipR i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderIsCovered_meets {w : ℕ} {prog : Program} {f covOneP : ℕ}
    (hproc : prog.procs[f]? = some (spiderIsCovered covOneP))
    (hone : Meets w prog covOneP ((spiderCoversOneSpec w).withCost fun (_, _, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderCoversOneCost cap)) :
    Meets w prog f ((spiderIsCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderIsCoveredCost k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, i, skipJ, skipL, skipR⟩ with
    hMem hInLen hSubLen hinfit hsubfit hmfit hlcfit hltfit hcapfit hifit hskJfit hskLfit hskRfit hw1
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- cov := 0
  sep_step -- c := 0
  sep_for (fun j (g : ℕ × ℕ) =>
    ⟨[cap, pIn, pSub, pMeta, pLCnt, pLTbl, i, skipJ, skipL, skipR, F.length, g.1, g.2, j],
      j ≤ F.length ∧ (g.1 = 0 ∨ g.1 = 1) ∧
        (g.1 = 1 ↔ ForestCoversSkip inId subId leafCnt leafTbl cap j skipJ skipL skipR i),
      (((F.length - j) * (spiderCoversOneCost cap + 35) + 15 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pMeta fMeta,
        Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl]⟩) with ⟨cov_t, c_t⟩
  · have hcov01 : cov_t = 0 ∨ cov_t = 1 := hinv_1
    have hcov_iff := hinv_2
    have h1 : (F.length - j) * (spiderCoversOneCost cap + 35) =
        (F.length - (j + 1)) * (spiderCoversOneCost cap + 35) + (spiderCoversOneCost cap + 35) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, F, i, j, skipJ, skipL, skipR)
      with hc01 hciff -- c := covOneP(...)
    sep_step -- if c
    · have hc1 : c = 1 := by wr_omega
      sep_step -- cov := 1
      exact ⟨fun _ => ⟨j, Nat.lt_succ_self j, hciff.mp hc1⟩, fun _ => rfl⟩
    · have hc0 : c = 0 := hcond
      sep_step -- skip
      rw [hcov_iff]
      constructor
      · rintro ⟨q, hq, hne, hrow⟩; exact ⟨q, by wr_omega, hne, hrow⟩
      · rintro ⟨q, hq, hne, hrow⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact ⟨q, hq', hne, hrow⟩
        · have := hciff.mpr ⟨hne, hrow⟩; wr_omega
  · sep_run
  · simp only [spiderIsCoveredCost, Nat.sub_zero]
    have h1 : F.length * (spiderCoversOneCost cap + 35) + F.length * 9 ≤
        F.length * (spiderCoversOneCost cap + 45) := by
      have : F.length * (spiderCoversOneCost cap + 35) + F.length * 9 =
          F.length * (spiderCoversOneCost cap + 44) := by ring
      rw [this]; exact Nat.mul_le_mul_left F.length (by wr_omega)
    have h2 : F.length * (spiderCoversOneCost cap + 45) ≤
        k * (spiderCoversOneCost cap + 45) := Nat.mul_le_mul_right _ hsc_le
    wr_omega
  · exact ⟨fun h => by wr_omega, fun ⟨q, hq, _⟩ => by wr_omega⟩

/-- Test whether all subwalls `0 .. m - 1` are covered, honoring `(skipJ, skipL, skipR)`. -/
wram_def spiderAllCovered (isCovP : ℕ)
    (cap, inId, subId, fMeta, leafCnt, leafTbl, m, skipJ, skipL, skipR) {
  ok := 1
  c := 0
  for i in 0 .. m {
    c := isCovP(cap, inId, subId, fMeta, leafCnt, leafTbl, i, skipJ, skipL, skipR)
    if c == 0 {
      ok := 0
    }
  }
  return ok
}

def spiderAllCoveredCost (k cap m : ℕ) : ℕ :=
  m * (spiderIsCoveredCost k cap + 45) + 45

def spiderAllCoveredSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m, skipJ, skipL, skipR) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, skipJ, skipL, skipR] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pMeta + 2 < 2 ^ w ∧
        pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ m < 2 ^ w ∧ skipJ < 2 ^ w ∧ skipL < 2 ^ w ∧ skipR < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, inId, subId, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, m, skipJ, skipL, skipR) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, skipJ, skipL, skipR] ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length skipJ skipL skipR i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderAllCovered_meets {w : ℕ} {prog : Program} {f isCovP : ℕ}
    (hproc : prog.procs[f]? = some (spiderAllCovered isCovP))
    (hcov : Meets w prog isCovP ((spiderIsCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderIsCoveredCost k cap)) :
    Meets w prog f ((spiderAllCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _, _, _) _ =>
      spiderAllCoveredCost k cap m) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m, skipJ, skipL, skipR⟩ with
    hMem hInLen hSubLen hinfit hsubfit hmfit hlcfit hltfit hcapfit hm_w hskJfit hskLfit hskRfit hw1
  sep_step -- ok := 1
  sep_step -- c := 0
  sep_for (fun i (g : ℕ × ℕ) =>
    ⟨[cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, skipJ, skipL, skipR, g.1, g.2, i],
      i ≤ m ∧ (g.1 = 0 ∨ g.1 = 1) ∧
        (g.1 = 1 ↔ ∀ q < i, ForestCoversSkip inId subId leafCnt leafTbl cap F.length skipJ skipL skipR q),
      (((m - i) * (spiderIsCoveredCost k cap + 35) + 15 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pMeta fMeta,
        Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl]⟩) with ⟨ok_t, c_t⟩
  · have hok01 : ok_t = 0 ∨ ok_t = 1 := hinv_1
    have hok_iff := hinv_2
    have h1 : (m - i) * (spiderIsCoveredCost k cap + 35) =
        (m - (i + 1)) * (spiderIsCoveredCost k cap + 35) + (spiderIsCoveredCost k cap + 35) := by
      rw [show m - i = m - (i + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, F, i, skipJ, skipL, skipR)
      with hc01 hciff -- c := isCovP(...)
    sep_step -- if c == 0
    · sep_step -- ok := 0
      constructor
      · intro h; wr_omega
      · intro hall; have := hciff.mpr (hall i (Nat.lt_succ_self i)); wr_omega
    · have hc1 : c = 1 := by wr_omega
      sep_step -- skip
      rw [hok_iff]
      constructor
      · intro hall q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact hall q hq'
        · exact hciff.mp hc1
      · intro hall q hq; exact hall q (by wr_omega)
  · sep_run
  · simp only [spiderAllCoveredCost, Nat.sub_zero]
    have h1 : m * (spiderIsCoveredCost k cap + 35) + m * 9 ≤
        m * (spiderIsCoveredCost k cap + 45) := by
      have : m * (spiderIsCoveredCost k cap + 35) + m * 9 =
          m * (spiderIsCoveredCost k cap + 44) := by ring
      rw [this]; exact Nat.mul_le_mul_left m (by wr_omega)
    wr_omega

/-! ## 3. `spiderEraseSpider`: Delete Spider `j` via `swapPop` -/

/-- Delete spider `j` by moving the last spider `last = sc - 1` into slot `j` and decrementing `sc`. -/
wram_def spiderEraseSpider (copyWithinP : ℕ)
    (cap, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, j) {
  sc := mem[fMeta + 0]
  last := sc - 1
  if j < last {
    mem[sKind + j] := mem[sKind + last]
    mem[sCenter + j] := mem[sCenter + last]
    mem[sDeg + j] := mem[sDeg + last]
    mem[leafCnt + j] := mem[leafCnt + last]
    tmp := copyWithinP(sSlot, last * cap, cap, j * cap)
    tmp := copyWithinP(leafTbl, last * cap, cap, j * cap)
    mem[fMeta + 0] := last
    return 0
  } else {
    mem[fMeta + 0] := last
    return 0
  }
}

def spiderEraseSpiderCost (cap : ℕ) : ℕ :=
  110 * cap + 180

def spiderEraseSpiderSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List RawSpider × ℕ) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j) args =>
    ⨆ (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, j] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        j < F.length ∧
        pMeta + 2 < 2 ^ w ∧ pKind + k < 2 ^ w ∧ pCen + k < 2 ^ w ∧ pDeg + k < 2 ^ w ∧
        pSlot + k * cap < 2 ^ w ∧ pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta fMeta * Assn.list pKind sKind * Assn.list pCen sCenter *
      Assn.list pDeg sDeg * Assn.list pSlot sSlot * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (n, k, cap, maxSlots, fMeta, _sKind, _sCenter, _sDeg, _sSlot, _leafCnt, _leafTbl,
      rayLen, rayBuf, F, j) args res =>
    ⨆ (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ) (pLCnt : ℕ) (pLTbl : ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ)
      (sSlot' : List ℕ) (leafCnt' : List ℕ) (leafTbl' : List ℕ),
      ⌜args = [cap, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, j] ∧ res = 0 ∧
        SpiderMem n k cap maxSlots fMeta' sKind' sCenter' sDeg' sSlot' leafCnt' leafTbl' rayLen rayBuf
          (swapPop F j) ∧
        fMeta'.getD 1 0 = fMeta.getD 1 0 ∧
        totalLeaves (swapPop F j) + 2 ≤ totalLeaves F⌝ *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' * Assn.list pLTbl leafTbl'

private lemma spiderMem_eraseSpider_swap {n k cap maxSlots j : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hj : j < F.length) (hjl : j < F.length - 1) :
    let last := F.length - 1
    SpiderMem n k cap maxSlots
      (fMeta.set 0 last)
      (sKind.set j (sKind.getD last 0))
      (sCenter.set j (sCenter.getD last 0))
      (sDeg.set j (sDeg.getD last 0))
      (copySlicePrefix sSlot sSlot (last * cap) (j * cap) cap)
      (leafCnt.set j (leafCnt.getD last 0))
      (copySlicePrefix leafTbl leafTbl (last * cap) (j * cap) cap)
      rayLen rayBuf (swapPop F j) := by
  intro last
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hsc_le := hMem.sCount_le
  have hj_cap_le : j * cap + cap ≤ last * cap := by
    have h1 : (j + 1) * cap ≤ last * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hlast_cap_le : last * cap + cap ≤ k * cap := by
    have h1 : (last + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  have hS1_len : (copySlicePrefix sSlot sSlot (last * cap) (j * cap) cap).length = k * cap := by
    rw [length_copySlicePrefix, hSlen]
  have hLT1_len : (copySlicePrefix leafTbl leafTbl (last * cap) (j * cap) cap).length = k * cap := by
    rw [length_copySlicePrefix, hLTlen]
  refine ⟨hMem.cap_eq, by simp [hmlen], by simp [hKlen], by simp [hClen], by simp [hDlen],
    hS1_len, by simp [hLClen], hLT1_len, hMem.rayLen_len, hMem.rayBuf_len,
    ?_, by rw [swapPop_length]; wr_omega, ?_, ?_⟩
  · rw [getD_set_self (by wr_omega), swapPop_length]
  · rw [getD_set_ne (by wr_omega)]; exact hMem.nextSlot_le
  · intro j' hj'
    rw [swapPop_length] at hj'
    have hget := swapPop_getElem_eq_swapPopIdx hj hj'
    have hidx_lt := swapPopIdx_lt hj hj'
    have hrep' := hMem.spider_rep (swapPopIdx F.length j j') hidx_lt
    rw [← hget] at hrep'
    have hgetK : (sKind.set j (sKind.getD last 0)).getD j' 0 = sKind.getD (swapPopIdx F.length j j') 0 := by
      simp only [swapPopIdx]; by_cases hjj : j' = j
      · subst hjj; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), getD_set_self (by wr_omega)]
      · rw [ite_eq_right_iff.mpr (fun h => (hjj h).elim), getD_set_ne hjj]
    have hgetC : (sCenter.set j (sCenter.getD last 0)).getD j' 0 = sCenter.getD (swapPopIdx F.length j j') 0 := by
      simp only [swapPopIdx]; by_cases hjj : j' = j
      · subst hjj; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), getD_set_self (by wr_omega)]
      · rw [ite_eq_right_iff.mpr (fun h => (hjj h).elim), getD_set_ne hjj]
    have hgetD : (sDeg.set j (sDeg.getD last 0)).getD j' 0 = sDeg.getD (swapPopIdx F.length j j') 0 := by
      simp only [swapPopIdx]; by_cases hjj : j' = j
      · subst hjj; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), getD_set_self (by wr_omega)]
      · rw [ite_eq_right_iff.mpr (fun h => (hjj h).elim), getD_set_ne hjj]
    have hgetLC : (leafCnt.set j (leafCnt.getD last 0)).getD j' 0 = leafCnt.getD (swapPopIdx F.length j j') 0 := by
      simp only [swapPopIdx]; by_cases hjj : j' = j
      · subst hjj; rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), getD_set_self (by wr_omega)]
      · rw [ite_eq_right_iff.mpr (fun h => (hjj h).elim), getD_set_ne hjj]
    have hgetS : ∀ q < cap, (copySlicePrefix sSlot sSlot (last * cap) (j * cap) cap).getD (j' * cap + q) 0 =
        sSlot.getD (swapPopIdx F.length j j' * cap + q) 0 := by
      intro q hq
      rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega)]
      simp only [swapPopIdx]
      by_cases hjj : j' = j
      · subst hjj
        rw [ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        congr 1; dsimp only [last]; wr_omega
      · have hnot : ¬ (j * cap ≤ j' * cap + q ∧ j' * cap + q < j * cap + cap) := by
          intro ⟨hlo, hhi⟩
          rcases Nat.lt_or_gt_of_ne hjj with hlt | hgt
          · have h1 : (j' + 1) * cap ≤ j * cap := Nat.mul_le_mul_right cap (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
          · have h1 : (j + 1) * cap ≤ j' * cap := Nat.mul_le_mul_right cap (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), ite_eq_right_iff.mpr (fun h => (hjj h).elim)]
    have hgetLT : ∀ q < cap, (copySlicePrefix leafTbl leafTbl (last * cap) (j * cap) cap).getD (j' * cap + q) 0 =
        leafTbl.getD (swapPopIdx F.length j j' * cap + q) 0 := by
      intro q hq
      rw [getD_copySlicePrefix _ _ _ _ _ _ (by wr_omega)]
      simp only [swapPopIdx]
      by_cases hjj : j' = j
      · subst hjj
        rw [ite_eq_left_iff.mpr (fun h => (h ⟨by wr_omega, by wr_omega⟩).elim),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        congr 1; dsimp only [last]; wr_omega
      · have hnot : ¬ (j * cap ≤ j' * cap + q ∧ j' * cap + q < j * cap + cap) := by
          intro ⟨hlo, hhi⟩
          rcases Nat.lt_or_gt_of_ne hjj with hlt | hgt
          · have h1 : (j' + 1) * cap ≤ j * cap := Nat.mul_le_mul_right cap (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
          · have h1 : (j + 1) * cap ≤ j' * cap := Nat.mul_le_mul_right cap (by wr_omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), ite_eq_right_iff.mpr (fun h => (hjj h).elim)]
    have hcap2 : 2 ≤ cap := by have := hMem.cap_eq; wr_omega
    cases hSp : (swapPop F j)[j']'(by rw [swapPop_length]; exact hj') with
    | two L =>
      rw [hSp] at hrep'; dsimp only at hrep'
      rcases hrep' with ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, hsl', hrl', hbuf'⟩
      refine ⟨by rw [hgetK]; exact hK', by rw [hgetD]; exact hD', by rw [hgetLC]; exact hLC',
        hL2, hLn, hLlt, by rw [hgetLT 0 (by wr_omega)]; exact hlt0, by rw [hgetLT 1 (by wr_omega)]; exact hlt1,
        by rw [hgetS 0 (by wr_omega), getD_set_ne (by wr_omega)]; exact hsl',
        by rw [hgetS 0 (by wr_omega)]; exact hrl',
        fun t ht => by rw [hgetS 0 (by wr_omega)]; exact hbuf' t ht⟩
    | many c' rs2 =>
      rw [hSp] at hrep'; dsimp only at hrep'
      rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
      refine ⟨by rw [hgetK]; exact hK', by rw [hgetC]; exact hC', by rw [hgetD]; exact hD',
        by rw [hgetLC]; exact hLC', h3', hrc', fun q hq => ?_⟩
      rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
      refine ⟨hR2, hRn, hRlt, by rw [hgetLT q (by wr_omega)]; exact hltq,
        by rw [hgetS q (by wr_omega), getD_set_ne (by wr_omega)]; exact hsl',
        by rw [hgetS q (by wr_omega)]; exact hrl',
        fun t ht => by rw [hgetS q (by wr_omega)]; exact hbuf' t ht⟩

private lemma spiderMem_eraseSpider_last {n k cap maxSlots j : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    (hj : j < F.length) (hjeq : j = F.length - 1) :
    SpiderMem n k cap maxSlots (fMeta.set 0 (F.length - 1)) sKind sCenter sDeg sSlot leafCnt leafTbl
      rayLen rayBuf (swapPop F j) := by
  have hmlen := hMem.meta_len
  have hsc_le := hMem.sCount_le
  refine ⟨hMem.cap_eq, by simp [hmlen], hMem.sKind_len, hMem.sCenter_len, hMem.sDeg_len,
    hMem.sSlot_len, hMem.leafCnt_len, hMem.leafTbl_len, hMem.rayLen_len, hMem.rayBuf_len,
    by rw [getD_set_self (by wr_omega), swapPop_length], by rw [swapPop_length]; wr_omega,
    by rw [getD_set_ne (by wr_omega)]; exact hMem.nextSlot_le, ?_⟩
  intro j' hj'
  rw [swapPop_length] at hj'
  have hne : j' ≠ j := by wr_omega
  have hget := swapPop_getElem_of_ne hj hj' hne
  have hrep' := hMem.spider_rep j' (by wr_omega)
  rw [← hget] at hrep'
  cases hSp : (swapPop F j)[j']'(by rw [swapPop_length]; exact hj') with
  | two L =>
    rw [hSp] at hrep'; dsimp only at hrep'
    rcases hrep' with ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, hsl', hrl', hbuf'⟩
    exact ⟨hK', hD', hLC', hL2, hLn, hLlt, hlt0, hlt1, by rw [getD_set_ne (by wr_omega)]; exact hsl', hrl', hbuf'⟩
  | many c' rs2 =>
    rw [hSp] at hrep'; dsimp only at hrep'
    rcases hrep' with ⟨hK', hC', hD', hLC', h3', hrc', hrays'⟩
    refine ⟨hK', hC', hD', hLC', h3', hrc', fun q hq => ?_⟩
    rcases hrays' q hq with ⟨hR2, hRn, hRlt, hltq, hsl', hrl', hbuf'⟩
    exact ⟨hR2, hRn, hRlt, hltq, by rw [getD_set_ne (by wr_omega)]; exact hsl', hrl', hbuf'⟩

theorem spiderEraseSpider_meets {w : ℕ} {prog : Program} {f copyWithinP : ℕ}
    (hproc : prog.procs[f]? = some (spiderEraseSpider copyWithinP))
    (hcw : Meets w prog copyWithinP ((copyWithinSpec w).withCost fun (_, _, len, _) _ => 55 * len + 40)) :
    Meets w prog f ((spiderEraseSpiderSpec w).withCost fun (_, _, cap, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderEraseSpiderCost cap) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j⟩ with hMem hj hmfit hkfit hcenfit hdfit hsfit hlcfit hltfit hcapfit hw1
  have hmlen := hMem.meta_len
  have hKlen := hMem.sKind_len
  have hClen := hMem.sCenter_len
  have hDlen := hMem.sDeg_len
  have hSlen := hMem.sSlot_len
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hsc_le := hMem.sCount_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
  have hleaves_dec : totalLeaves (swapPop F j) + 2 ≤ totalLeaves F := by
    have hsp := totalLeaves_swapPop hj
    have h2 := hMem.leaves_ge_two hj
    wr_omega
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- last := sc - 1
  subst hlast
  sep_step -- if j < last
  · have hlast_k : F.length - 1 < k := by wr_omega
    have hgetK : sKind[F.length - 1]'(by wr_omega) = sKind.getD (F.length - 1) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetC : sCenter[F.length - 1]'(by wr_omega) = sCenter.getD (F.length - 1) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetD : sDeg[F.length - 1]'(by wr_omega) = sDeg.getD (F.length - 1) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetLC : leafCnt[F.length - 1]'(by wr_omega) = leafCnt.getD (F.length - 1) 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hj_cap_le : j * cap + cap ≤ (F.length - 1) * cap := by
      have h1 : (j + 1) * cap ≤ (F.length - 1) * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hlast_cap_le : (F.length - 1) * cap + cap ≤ k * cap := by
      have h1 : (F.length - 1 + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    sep_step -- mem[sKind + j] := mem[sKind + last]
    simp only [hgetK]
    sep_step -- mem[sCenter + j] := mem[sCenter + last]
    simp only [hgetC]
    sep_step -- mem[sDeg + j] := mem[sDeg + last]
    simp only [hgetD]
    sep_step -- mem[leafCnt + j] := mem[leafCnt + last]
    simp only [hgetLC]
    sep_step from (sSlot, (F.length - 1) * cap, cap, j * cap) -- copyWithinP(sSlot, ...)
    sep_step from (leafTbl, (F.length - 1) * cap, cap, j * cap) -- copyWithinP(leafTbl, ...)
    sep_run
    · simp only [spiderEraseSpiderCost]; wr_omega
    · exact spiderMem_eraseSpider_swap hMem hj hcond
  · sep_run
    · simp only [spiderEraseSpiderCost]; wr_omega
    · exact spiderMem_eraseSpider_last hMem hj (by wr_omega)

/-! ## 4. Read-Only Redundancy Finders & `spiderPruneStep` / `spiderPrune` -/

/-- Scan `j ∈ 0 .. sc - 1` for a redundant spider; returns `hj < sc` if one exists, else `sc`. -/
wram_def spiderFindRedundantSpider (allCovP : ℕ) (cap, inId, subId, fMeta, leafCnt, leafTbl, m) {
  sc := mem[fMeta + 0]
  res := sc
  ok := 0
  for j in 0 .. sc {
    ok := allCovP(cap, inId, subId, fMeta, leafCnt, leafTbl, m, j, sc, 0)
    if ok {
      res := j
    }
  }
  return res
}

def spiderFindRedSpiderCost (k cap m : ℕ) : ℕ :=
  k * (spiderAllCoveredCost k cap m + 45) + 45

def spiderFindRedSpiderSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pMeta + 2 < 2 ^ w ∧
        pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ k < 2 ^ w ∧ m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, inId, subId, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, m) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m] ∧
        res ≤ F.length ∧
        (res < F.length → ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length res F.length 0 i) ∧
        (res = F.length → ∀ j < F.length, ¬ ∀ i < m,
          ForestCoversSkip inId subId leafCnt leafTbl cap F.length j F.length 0 i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderFindRedSpider_meets {w : ℕ} {prog : Program} {f allCovP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindRedundantSpider allCovP))
    (hall : Meets w prog allCovP ((spiderAllCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _, _, _) _ =>
      spiderAllCoveredCost k cap m)) :
    Meets w prog f ((spiderFindRedSpiderSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m) _ =>
      spiderFindRedSpiderCost k cap m) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m⟩ with
    hMem hInLen hSubLen hinfit hsubfit hmfit hlcfit hltfit hcapfit hk_w hm_w hw1
  have hmlen := hMem.meta_len
  have hsc_le := hMem.sCount_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- res := sc
  sep_step -- ok := 0
  sep_for (fun j (g : ℕ × ℕ) =>
    ⟨[cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, F.length, g.1, g.2, j],
      j ≤ F.length ∧ g.1 ≤ F.length ∧
        (g.1 < F.length → ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length g.1 F.length 0 i) ∧
        (g.1 = F.length → ∀ q < j, ¬ ∀ i < m,
          ForestCoversSkip inId subId leafCnt leafTbl cap F.length q F.length 0 i),
      (((F.length - j) * (spiderAllCoveredCost k cap m + 35) + 15 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pMeta fMeta,
        Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl]⟩) with ⟨res_t, ok_t⟩
  · have hres_le : res_t ≤ F.length := hinv_1
    have hres_hit := hinv_2
    have hres_miss := hinv_3
    have h1 : (F.length - j) * (spiderAllCoveredCost k cap m + 35) =
        (F.length - (j + 1)) * (spiderAllCoveredCost k cap m + 35) + (spiderAllCoveredCost k cap m + 35) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, F, m, j, F.length, 0)
      with hok01 hokiff -- ok := allCovP(...)
    sep_step -- if ok
    · have hok1 : ok = 1 := by wr_omega
      sep_step -- res := j
      intro _; exact hokiff.mp hok1
    · have hok0 : ok = 0 := hcond
      sep_step -- skip
      intro heq q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
      · exact hres_miss heq q hq'
      · intro hall'; have := hokiff.mpr hall'; wr_omega
  · sep_run
  · simp only [spiderFindRedSpiderCost, Nat.sub_zero]
    have h1 : F.length * (spiderAllCoveredCost k cap m + 35) + F.length * 9 ≤
        F.length * (spiderAllCoveredCost k cap m + 45) := by
      have : F.length * (spiderAllCoveredCost k cap m + 35) + F.length * 9 =
          F.length * (spiderAllCoveredCost k cap m + 44) := by ring
      rw [this]; exact Nat.mul_le_mul_left F.length (by wr_omega)
    have h2 : F.length * (spiderAllCoveredCost k cap m + 45) ≤
        k * (spiderAllCoveredCost k cap m + 45) := Nat.mul_le_mul_right _ hsc_le
    wr_omega

/-- Scan `r ∈ 0 .. lc - 1` of spider `j` for a redundant leaf; returns `r < lc` if found, else `lc`. -/
wram_def spiderFindRedLeafInRow (allCovP : ℕ) (cap, inId, subId, fMeta, leafCnt, leafTbl, m, j) {
  sc := mem[fMeta + 0]
  lc := mem[leafCnt + j]
  res := lc
  ok := 0
  for r in 0 .. lc {
    ok := allCovP(cap, inId, subId, fMeta, leafCnt, leafTbl, m, sc, j, r)
    if ok {
      res := r
    }
  }
  return res
}

def spiderFindRedLeafInRowCost (k cap m : ℕ) : ℕ :=
  cap * (spiderAllCoveredCost k cap m + 45) + 55

def spiderFindRedLeafInRowSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m, j) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, j] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧ j < F.length ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pMeta + 2 < 2 ^ w ∧
        pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        cap < 2 ^ w ∧ k < 2 ^ w ∧ m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, inId, subId, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, m, j) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, j] ∧
        res ≤ leafCnt.getD j 0 ∧
        (res < leafCnt.getD j 0 → ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length j res i) ∧
        (res = leafCnt.getD j 0 → ∀ r < leafCnt.getD j 0, ¬ ∀ i < m,
          ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length j r i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderFindRedLeafInRow_meets {w : ℕ} {prog : Program} {f allCovP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindRedLeafInRow allCovP))
    (hall : Meets w prog allCovP ((spiderAllCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _, _, _) _ =>
      spiderAllCoveredCost k cap m)) :
    Meets w prog f ((spiderFindRedLeafInRowSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _) _ =>
      spiderFindRedLeafInRowCost k cap m) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, m, j⟩ with
    hMem hInLen hSubLen hj hinfit hsubfit hmfit hlcfit hltfit hcapfit hk_w hm_w hw1
  have hmlen := hMem.meta_len
  have hLClen := hMem.leafCnt_len
  have hsc_le := hMem.sCount_le
  have hj_k : j < k := lt_of_lt_of_le hj hsc_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
  wr_set lc0 := leafCnt.getD j 0
  have hlc_le : lc0 ≤ cap := hMem.leafCnt_le_cap hj
  have hgetLC : leafCnt[j]'(by wr_omega) = lc0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- lc := mem[leafCnt + j]
  simp only [hgetLC]
  sep_step -- res := lc
  sep_step -- ok := 0
  sep_for (fun r (g : ℕ × ℕ) =>
    ⟨[cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, j, F.length, lc0, g.1, g.2, r],
      r ≤ lc0 ∧ g.1 ≤ lc0 ∧
        (g.1 < lc0 → ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length j g.1 i) ∧
        (g.1 = lc0 → ∀ q < r, ¬ ∀ i < m,
          ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length j q i),
      (((lc0 - r) * (spiderAllCoveredCost k cap m + 35) + 15 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pMeta fMeta,
        Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl]⟩) with ⟨res_t, ok_t⟩
  · have hres_le : res_t ≤ lc0 := hinv_1
    have hres_hit := hinv_2
    have hres_miss := hinv_3
    have h1 : (lc0 - r) * (spiderAllCoveredCost k cap m + 35) =
        (lc0 - (r + 1)) * (spiderAllCoveredCost k cap m + 35) + (spiderAllCoveredCost k cap m + 35) := by
      rw [show lc0 - r = lc0 - (r + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, F, m, F.length, j, r)
      with hok01 hokiff -- ok := allCovP(...)
    sep_step -- if ok
    · have hok1 : ok = 1 := by wr_omega
      sep_step -- res := r
      intro _; exact hokiff.mp hok1
    · have hok0 : ok = 0 := hcond
      sep_step -- skip
      intro heq q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
      · exact hres_miss heq q hq'
      · intro hall'; have := hokiff.mpr hall'; wr_omega
  · sep_run
  · simp only [spiderFindRedLeafInRowCost, Nat.sub_zero]
    have h1 : lc0 * (spiderAllCoveredCost k cap m + 35) + lc0 * 9 ≤
        lc0 * (spiderAllCoveredCost k cap m + 45) := by
      have : lc0 * (spiderAllCoveredCost k cap m + 35) + lc0 * 9 =
          lc0 * (spiderAllCoveredCost k cap m + 44) := by ring
      rw [this]; exact Nat.mul_le_mul_left lc0 (by wr_omega)
    have h2 : lc0 * (spiderAllCoveredCost k cap m + 45) ≤
        cap * (spiderAllCoveredCost k cap m + 45) := Nat.mul_le_mul_right _ hlc_le
    wr_omega

/-- Scan all `j < sc` with `leafCnt[j] ≥ 3` for a redundant leaf, writing `(found, j, r)` to `hitBuf`. -/
wram_def spiderFindRedLeaf (findInRowP : ℕ) (cap, inId, subId, fMeta, leafCnt, leafTbl, m, hitBuf) {
  mem[hitBuf + 0] := 0
  sc := mem[fMeta + 0]
  lc := 0
  r := 0
  for j in 0 .. sc {
    lc := mem[leafCnt + j]
    if 2 < lc {
      r := findInRowP(cap, inId, subId, fMeta, leafCnt, leafTbl, m, j)
      if r < lc {
        mem[hitBuf + 0] := 1
        mem[hitBuf + 1] := j
        mem[hitBuf + 2] := r
      }
    }
  }
  return 0
}

def spiderFindRedLeafCost (k cap m : ℕ) : ℕ :=
  k * (spiderFindRedLeafInRowCost k cap m + 65) + 55

def spiderFindRedLeafSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List RawSpider × ℕ) where
  pre := fun (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, H, F, m) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, pHit] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        inId.length = n ∧ subId.length = n ∧ H.length = 4 ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pMeta + 2 < 2 ^ w ∧
        pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        cap < 2 ^ w ∧ k < 2 ^ w ∧ m < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl * Assn.list pHit H
  post := fun (_n, _k, cap, _maxSlots, inId, subId, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, _H, F, m) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ) (H' : List ℕ),
      ⌜args = [cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, pHit] ∧ res = 0 ∧
        H'.length = 4 ∧ (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H'.getD 0 0 = 1 →
          H'.getD 1 0 < F.length ∧ 3 ≤ leafCnt.getD (H'.getD 1 0) 0 ∧
          H'.getD 2 0 < leafCnt.getD (H'.getD 1 0) 0 ∧
          ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length (H'.getD 1 0) (H'.getD 2 0) i) ∧
        (H'.getD 0 0 = 0 → ∀ j < F.length, 3 ≤ leafCnt.getD j 0 →
          ∀ r < leafCnt.getD j 0, ¬ ∀ i < m,
            ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length j r i)⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pMeta fMeta *
      Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl * Assn.list pHit H'

theorem spiderFindRedLeaf_meets {w : ℕ} {prog : Program} {f findInRowP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindRedLeaf findInRowP))
    (hrow : Meets w prog findInRowP ((spiderFindRedLeafInRowSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _) _ =>
      spiderFindRedLeafInRowCost k cap m)) :
    Meets w prog f ((spiderFindRedLeafSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m) _ =>
      spiderFindRedLeafCost k cap m) := by
  sep_enter ⟨n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, H, F, m⟩ with
    hMem hInLen hSubLen hHlen hinfit hsubfit hmfit hlcfit hltfit hhfit hcapfit hk_w hm_w hw1
  have hmlen := hMem.meta_len
  have hLClen := hMem.leafCnt_len
  have hsc_le := hMem.sCount_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
  sep_step -- mem[hitBuf + 0] := 0
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- lc := 0
  sep_step -- r := 0
  sep_for (fun j (g : List ℕ × ℕ × ℕ) =>
    ⟨[cap, pIn, pSub, pMeta, pLCnt, pLTbl, m, pHit, F.length, g.2.1, g.2.2, j],
      j ≤ F.length ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
        (g.1.getD 0 0 = 1 →
          g.1.getD 1 0 < F.length ∧ 3 ≤ leafCnt.getD (g.1.getD 1 0) 0 ∧
          g.1.getD 2 0 < leafCnt.getD (g.1.getD 1 0) 0 ∧
          ∀ i < m, ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length (g.1.getD 1 0) (g.1.getD 2 0) i) ∧
        (g.1.getD 0 0 = 0 → ∀ q < j, 3 ≤ leafCnt.getD q 0 →
          ∀ r < leafCnt.getD q 0, ¬ ∀ i < m,
            ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length q r i),
      (((F.length - j) * (spiderFindRedLeafInRowCost k cap m + 55) + 15 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pMeta fMeta,
        Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl, Assn.list pHit g.1]⟩) with ⟨Ht, lc_t, r_t⟩
  · have hHt_len : Ht.length = 4 := hinv_1
    have hHt01 : Ht.getD 0 0 = 0 ∨ Ht.getD 0 0 = 1 := hinv_2
    have hHt_hit := hinv_3
    have hHt_miss := hinv_4
    have hj_k : j < k := by wr_omega
    wr_set lc0 := leafCnt.getD j 0
    have hgetLC : leafCnt[j]'(by wr_omega) = lc0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have h1 : (F.length - j) * (spiderFindRedLeafInRowCost k cap m + 55) =
        (F.length - (j + 1)) * (spiderFindRedLeafInRowCost k cap m + 55) +
          (spiderFindRedLeafInRowCost k cap m + 55) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- lc := mem[leafCnt + j]
    simp only [hgetLC]
    sep_step -- if 2 < lc
    · sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
          leafCnt, leafTbl, rayLen, rayBuf, F, m, j)
        with hr_le hr_hit hr_miss -- r := findInRowP(...)
      sep_step -- if r < lc
      · sep_run
        · have h1l : (Ht.set 0 1).length = 4 := by simp [hHt_len]
          have h2l : ((Ht.set 0 1).set 1 j).length = 4 := by simp [h1l]
          rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
          exact Or.inr rfl
        · intro _
          have h1l : (Ht.set 0 1).length = 4 := by simp [hHt_len]
          have h2l : ((Ht.set 0 1).set 1 j).length = 4 := by simp [h1l]
          have hget1 : (((Ht.set 0 1).set 1 j).set 2 r).getD 1 0 = j := by
            rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
          have hget2 : (((Ht.set 0 1).set 1 j).set 2 r).getD 2 0 = r := getD_set_self (by wr_omega)
          rw [hget1, hget2]
          exact ⟨by wr_omega, by wr_omega, hcond_1, hr_hit hcond_1⟩
        · intro h0
          have h1l : (Ht.set 0 1).length = 4 := by simp [hHt_len]
          rw [getD_set_ne (by wr_omega), getD_set_ne (by wr_omega), getD_set_self (by wr_omega)] at h0; wr_omega
      · sep_run
        intro h0 q hq h3q r' hr'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact hHt_miss h0 q hq' h3q r' hr'
        · exact hr_miss (by wr_omega) r' hr'
    · sep_run
      intro h0 q hq h3q r' hr'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
      · exact hHt_miss h0 q hq' h3q r' hr'
      · wr_omega
  · sep_run
  · simp only [spiderFindRedLeafCost, Nat.sub_zero]
    have h1 : F.length * (spiderFindRedLeafInRowCost k cap m + 55) + F.length * 9 ≤
        F.length * (spiderFindRedLeafInRowCost k cap m + 65) := by
      have : F.length * (spiderFindRedLeafInRowCost k cap m + 55) + F.length * 9 =
          F.length * (spiderFindRedLeafInRowCost k cap m + 64) := by ring
      rw [this]; exact Nat.mul_le_mul_left F.length (by wr_omega)
    have h2 : F.length * (spiderFindRedLeafInRowCost k cap m + 65) ≤
        k * (spiderFindRedLeafInRowCost k cap m + 65) := Nat.mul_le_mul_right _ hsc_le
    wr_omega
  · exact Or.inl (getD_set_self (by wr_omega))
  · intro h; rw [getD_set_self (by wr_omega)] at h; wr_omega

/-- One pruning step: erase a redundant spider if one exists, else erase a redundant leaf of a
`≥ 3`-leaf spider if one exists, else return `0` (certifying `RawForestLocalMin`). -/
wram_def spiderPruneStep (findRedSpiderP findRedLeafP eraseSpiderP dropRayP : ℕ)
    (n, cap, inId, subId, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, m) {
  sc := mem[fMeta + 0]
  hj := findRedSpiderP(cap, inId, subId, fMeta, leafCnt, leafTbl, m)
  if hj < sc {
    tmp := eraseSpiderP(cap, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, hj)
    return 1
  } else {
    tmp := findRedLeafP(cap, inId, subId, fMeta, leafCnt, leafTbl, m, hitBuf)
    if mem[hitBuf + 0] {
      hj := mem[hitBuf + 1]
      hr := mem[hitBuf + 2]
      tmp := dropRayP(n, cap, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, hj, hr)
      return 1
    } else {
      return 0
    }
  }
}

def spiderPruneStepCost (n k cap m : ℕ) : ℕ :=
  spiderFindRedSpiderCost k cap m + spiderFindRedLeafCost k cap m +
    spiderEraseSpiderCost cap + spiderDropRayCost n + 120

/-- Parameter bundle for `spiderPruneStepSpec` and `spiderPruneSpec`. -/
structure PruneArg where
  n : ℕ
  k : ℕ
  cap : ℕ
  maxSlots : ℕ
  m : ℕ
  G_off : Graph
  W_V : Set ℕ
  H_sub : Fin k → GM13.Wall ℕ ℕ
  inId : List ℕ
  subId : List ℕ
  H : List ℕ
  fMeta : List ℕ
  sKind : List ℕ
  sCenter : List ℕ
  sDeg : List ℕ
  sSlot : List ℕ
  leafCnt : List ℕ
  leafTbl : List ℕ
  rayLen : List ℕ
  rayBuf : List ℕ
  F : List RawSpider
  potBound : ℕ

def spiderPruneStepSpec (w : ℕ) : Spec PruneArg where
  pre := fun a args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [a.n, a.cap, pIn, pSub, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m] ∧
        a.G_off.n = a.n ∧ a.m ≤ a.k ∧ a.H.length = 4 ∧
        SubwallLabels a.n a.k a.H_sub a.inId a.subId ∧
        SpiderMem a.n a.k a.cap a.maxSlots a.fMeta a.sKind a.sCenter a.sDeg a.sSlot
          a.leafCnt a.leafTbl a.rayLen a.rayBuf a.F ∧
        RawForestValid a.G_off a.W_V a.H_sub a.m a.F ∧
        a.fMeta.getD 1 0 + totalLeaves a.F ≤ a.potBound ∧
        a.potBound ≤ a.maxSlots ∧
        pIn + a.n < 2 ^ w ∧ pSub + a.n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        SpiderPtrsFit w a.n a.k a.cap a.maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.list pIn a.inId * Assn.list pSub a.subId * Assn.list pHit a.H *
      Assn.list pMeta a.fMeta * Assn.list pKind a.sKind * Assn.list pCen a.sCenter *
      Assn.list pDeg a.sDeg * Assn.list pSlot a.sSlot * Assn.list pLCnt a.leafCnt *
      Assn.list pLTbl a.leafTbl * Assn.list pRLen a.rayLen * Assn.list pRBuf a.rayBuf
  post := fun a args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (H' : List ℕ) (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ)
      (sSlot' : List ℕ) (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [a.n, a.cap, pIn, pSub, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m] ∧
        H'.length = 4 ∧ (res = 0 ∨ res = 1) ∧
        ∃ F' : List RawSpider,
          SpiderMem a.n a.k a.cap a.maxSlots fMeta' sKind' sCenter' sDeg' sSlot'
            leafCnt' leafTbl' rayLen' rayBuf' F' ∧
          RawForestValid a.G_off a.W_V a.H_sub a.m F' ∧
          fMeta'.getD 1 0 + totalLeaves F' ≤ a.potBound ∧
          (res = 1 → totalLeaves F' + 1 ≤ totalLeaves a.F) ∧
          (res = 0 → F' = a.F ∧ RawForestLocalMin a.H_sub a.m F')⌝ *
      Assn.list pIn a.inId * Assn.list pSub a.subId * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

set_option maxHeartbeats 600000 in
theorem spiderPruneStep_meets {w : ℕ} {prog : Program}
    {f findRedSpiderP findRedLeafP eraseSpiderP dropRayP : ℕ}
    (hproc : prog.procs[f]? = some (spiderPruneStep findRedSpiderP findRedLeafP eraseSpiderP dropRayP))
    (hfrs : Meets w prog findRedSpiderP ((spiderFindRedSpiderSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, m) _ =>
      spiderFindRedSpiderCost k cap m))
    (hfrl : Meets w prog findRedLeafP ((spiderFindRedLeafSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m) _ =>
      spiderFindRedLeafCost k cap m))
    (her : Meets w prog eraseSpiderP ((spiderEraseSpiderSpec w).withCost fun (_, _, cap, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderEraseSpiderCost cap))
    (hdr : Meets w prog dropRayP ((spiderDropRaySpec w).withCost fun (n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderDropRayCost n)) :
    Meets w prog f ((spiderPruneStepSpec w).withCost fun a _ =>
      spiderPruneStepCost a.n a.k a.cap a.m) := by
  sep_enter a with hGn hmk hHlen hLab hMem hValid hpot hpot_le hinfit hsubfit hhfit hfit
  rcases a with ⟨n, k, cap, maxSlots, m, G_off, W_V, H_sub, inId, subId, H,
    fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F, potBound⟩
  dsimp only at hGn hmk hHlen hLab hMem hValid hpot hpot_le hinfit hsubfit hhfit hfit ⊢
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit, hlcfit, hltfit, hrlfit, hrbfit, hnfit, hk_w, hcap_w, hms_w, hw1⟩
  have hInLen : inId.length = n := hLab.1
  have hSubLen : subId.length = n := hLab.2.1
  have hmlen := hMem.meta_len
  have hsc_le := hMem.sCount_le
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hMem.sCount_eq
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
      leafCnt, leafTbl, rayLen, rayBuf, F, m)
    with hhj_le hhj_hit hhj_miss -- hj := findRedSpiderP(...)
  sep_step -- if hj < sc
  · -- Erase redundant spider `hj`
    have hred_spider : ∀ i : Fin k, i.1 < m →
        ∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ hj ∧ (F[j']'hj').Covers (H_sub i) := by
      intro i hi
      obtain ⟨j', hj', hne, hrow⟩ := hhj_hit hcond i.1 hi
      rw [ite_eq_right_iff.mpr (fun h => by wr_omega)] at hrow
      exact ⟨j', hj', hne, (hMem.rowCoversSkip_noSkip_iff hLab hj' i).mp hrow⟩
    have hValid' : RawForestValid G_off W_V H_sub m (swapPop F hj) :=
      rawForestEraseSpider_valid hValid hcond hred_spider
    sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
        rayLen, rayBuf, F, hj)
      with hMem' hns_eq hleaves_dec -- tmp := eraseSpiderP(...)
    sep_run
    · simp only [spiderPruneStepCost]; wr_omega
    · exact ⟨swapPop F hj, hMem', hValid', by wr_omega, fun _ => by wr_omega, fun h => by wr_omega⟩
  · -- No redundant spider; scan for a redundant leaf
    have hhj_eq : hj = F.length := by wr_omega
    sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, H, F, m)
      with hH'len hH'01 hH'hit hH'miss -- tmp := findRedLeafP(...)
    have hgetH0 : H'[0]'(by wr_omega) = H'.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if mem[hitBuf + 0]
    · have hH'1 : H'.getD 0 0 = 1 := by
        rcases hH'01 with h0 | h1
        · exact (hcond_1 (by rw [hgetH0]; exact h0)).elim
        · exact h1
      rcases hH'hit hH'1 with ⟨hj1, h3lc, hr1, hall_cov⟩
      wr_set j0 := H'.getD 1 0
      wr_set r0 := H'.getD 2 0
      have hgetH1 : H'[1]'(by wr_omega) = j0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hgetH2 : H'[2]'(by wr_omega) = r0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hrep := hMem.spider_rep j0 hj1
      have hlc_eq := hMem.leafCnt_eq hj1
      cases hFj : F[j0]'hj1 with
      | two L =>
        rw [hFj] at hlc_eq
        have h2 : (RawSpider.two L).leaves.length = 2 := rfl
        rw [h2] at hlc_eq; wr_omega
      | many c rs =>
        rw [hFj] at hrep hlc_eq; dsimp only at hrep
        simp only [RawSpider.leaves, List.length_map] at hlc_eq
        have hr_lt : r0 < rs.length := by wr_omega
        have h3rs : 3 ≤ rs.length := by wr_omega
        have hnd : (F[j0]'hj1).leaves.Nodup := (hValid.spiders_valid _ (List.getElem_mem hj1)).leaves_nodup
        have hred_leaf : ∀ i : Fin k, i.1 < m →
            (∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ j0 ∧ (F[j']'hj').Covers (H_sub i)) ∨
            (∃ v ∈ (F[j0]'hj1).leaves, ∃ u ∈ (F[j0]'hj1).leaves,
              v ≠ (rs[r0]'hr_lt).getLastD 0 ∧ u ≠ (rs[r0]'hr_lt).getLastD 0 ∧
              v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph)) := by
          intro i hi
          obtain ⟨j', hj', _, hrow⟩ := hall_cov i.1 hi
          by_cases hjj : j' = j0
          · subst hjj
            rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at hrow
            exact Or.inr ((hMem.rowCoversSkip_skipLeaf_iff hLab hj' hFj hnd hr_lt i).mp hrow)
          · rw [ite_eq_right_iff.mpr (fun h => (hjj h).elim)] at hrow
            exact Or.inl ⟨j', hj', hjj, (hMem.rowCoversSkip_noSkip_iff hLab hj' i).mp hrow⟩
        have hValid' : RawForestValid G_off W_V H_sub m (F.set j0 (RawSpider.dropRay c r0 rs)) :=
          rawForestEraseLeaf_valid hValid hj1 hFj hr_lt hred_leaf
        have hleaves_dec : totalLeaves (F.set j0 (RawSpider.dropRay c r0 rs)) + 1 = totalLeaves F :=
          totalLeaves_eraseLeaf hj1 hFj hr_lt h3rs
        have hns_room : fMeta.getD 1 0 + 1 ≤ maxSlots := by
          have := totalLeaves_swapPop hj1
          have := hMem.leaves_ge_two hj1
          wr_omega
        sep_step -- hj := mem[hitBuf + 1]
        simp only [hgetH1]
        sep_step -- hr := mem[hitBuf + 2]
        simp only [hgetH2]
        sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
            rayLen, rayBuf, F, j0, r0, c, rs)
          with hMem' hns_le hns_ge hpres -- tmp := dropRayP(...)
        · sep_run
          · simp only [spiderPruneStepCost]; wr_omega
          · exact ⟨F.set j0 (RawSpider.dropRay c r0 rs), hMem', hValid', by wr_omega,
              fun _ => by wr_omega, fun h => by wr_omega⟩
        · exact ⟨hj1, hFj⟩
        · intro h3eq; rw [← hGn]
          exact rawForestValid_dropRay_demote_le hValid hj1 hFj hr_lt h3eq
    · -- Neither a redundant spider nor a redundant leaf exists → `RawForestLocalMin`!
      have hH'0 : H'.getD 0 0 = 0 := by rw [← hgetH0]; exact hcond_1
      have hloc : RawForestLocalMin H_sub m F := by
        refine ⟨fun j0 hj0 hall => ?_, fun j0 hj0 w0 h3w hw0 hall => ?_⟩
        · apply hhj_miss hhj_eq j0 hj0
          intro i hi
          obtain ⟨j', hj', hne, hcov⟩ := hall ⟨i, by wr_omega⟩ hi
          refine ⟨j', hj', hne, ?_⟩
          rw [ite_eq_right_iff.mpr (fun h => by wr_omega)]
          exact (hMem.rowCoversSkip_noSkip_iff hLab hj' ⟨i, by wr_omega⟩).mpr hcov
        · have hlc_eq := hMem.leafCnt_eq hj0
          cases hFj : F[j0]'hj0 with
          | two L => rw [hFj] at h3w; simp [RawSpider.leaves] at h3w
          | many c rs =>
            rw [hFj] at hw0 h3w hlc_eq
            simp only [RawSpider.leaves, List.mem_map] at hw0
            rcases hw0 with ⟨Q, hQ, rfl⟩
            rcases List.mem_iff_getElem.mp hQ with ⟨r0, hr0, rfl⟩
            simp only [RawSpider.leaves, List.length_map] at h3w hlc_eq
            have hnd : (F[j0]'hj0).leaves.Nodup := (hValid.spiders_valid _ (List.getElem_mem hj0)).leaves_nodup
            apply hH'miss hH'0 j0 hj0 (by wr_omega) r0 (by wr_omega)
            intro i hi
            rcases hall ⟨i, by wr_omega⟩ hi with ⟨j', hj', hne, hcov⟩ | ⟨v, hv, u, hu, hvn, hun, hvin, huout⟩
            · refine ⟨j', hj', by wr_omega, ?_⟩
              rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
              exact (hMem.rowCoversSkip_noSkip_iff hLab hj' ⟨i, by wr_omega⟩).mpr hcov
            · refine ⟨j0, hj0, by wr_omega, ?_⟩
              rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
              exact (hMem.rowCoversSkip_skipLeaf_iff hLab hj0 hFj hnd hr0 ⟨i, by wr_omega⟩).mpr
                ⟨v, hv, u, hu, hvn, hun, hvin, huout⟩
      sep_run
      · simp only [spiderPruneStepCost]; wr_omega
      · exact ⟨F, hMem, hValid, hpot, fun h => by wr_omega, fun _ => ⟨rfl, hloc⟩⟩

/-- Iteratively prune redundant spiders and leaves for `maxSteps = potBound + 1` steps so that
`RawForestLocalMin H_sub m F` holds on exit. -/
wram_def spiderPrune (pruneStepP : ℕ)
    (n, cap, inId, subId, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, m, maxSteps) {
  changed := 1
  tmp := 0
  for step in 0 .. maxSteps {
    if changed {
      changed := pruneStepP(n, cap, inId, subId, hitBuf, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, m)
      tmp := 0
    }
  }
  return 0
}

def spiderPruneCost (n k cap m potBound : ℕ) : ℕ :=
  (potBound + 1) * (spiderPruneStepCost n k cap m + 45) + 55

def spiderPruneSpec (w : ℕ) : Spec PruneArg where
  pre := fun a args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [a.n, a.cap, pIn, pSub, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m, a.potBound + 1] ∧
        a.G_off.n = a.n ∧ a.m ≤ a.k ∧ a.H.length = 4 ∧
        SubwallLabels a.n a.k a.H_sub a.inId a.subId ∧
        SpiderMem a.n a.k a.cap a.maxSlots a.fMeta a.sKind a.sCenter a.sDeg a.sSlot
          a.leafCnt a.leafTbl a.rayLen a.rayBuf a.F ∧
        RawForestValid a.G_off a.W_V a.H_sub a.m a.F ∧
        a.fMeta.getD 1 0 + totalLeaves a.F ≤ a.potBound ∧
        a.potBound ≤ a.maxSlots ∧ a.potBound + 1 < 2 ^ w ∧
        pIn + a.n < 2 ^ w ∧ pSub + a.n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        SpiderPtrsFit w a.n a.k a.cap a.maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.list pIn a.inId * Assn.list pSub a.subId * Assn.list pHit a.H *
      Assn.list pMeta a.fMeta * Assn.list pKind a.sKind * Assn.list pCen a.sCenter *
      Assn.list pDeg a.sDeg * Assn.list pSlot a.sSlot * Assn.list pLCnt a.leafCnt *
      Assn.list pLTbl a.leafTbl * Assn.list pRLen a.rayLen * Assn.list pRBuf a.rayBuf
  post := fun a args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (H' : List ℕ) (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ)
      (sSlot' : List ℕ) (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [a.n, a.cap, pIn, pSub, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m, a.potBound + 1] ∧ res = 0 ∧
        H'.length = 4 ∧
        ∃ F' : List RawSpider,
          SpiderMem a.n a.k a.cap a.maxSlots fMeta' sKind' sCenter' sDeg' sSlot'
            leafCnt' leafTbl' rayLen' rayBuf' F' ∧
          RawForestValid a.G_off a.W_V a.H_sub a.m F' ∧
          RawForestLocalMin a.H_sub a.m F' ∧
          fMeta'.getD 1 0 + totalLeaves F' ≤ a.potBound⌝ *
      Assn.list pIn a.inId * Assn.list pSub a.subId * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

theorem spiderPrune_meets {w : ℕ} {prog : Program} {f pruneStepP : ℕ}
    (hproc : prog.procs[f]? = some (spiderPrune pruneStepP))
    (hstep : Meets w prog pruneStepP ((spiderPruneStepSpec w).withCost fun a _ =>
      spiderPruneStepCost a.n a.k a.cap a.m)) :
    Meets w prog f ((spiderPruneSpec w).withCost fun a _ =>
      spiderPruneCost a.n a.k a.cap a.m a.potBound) := by
  sep_enter a with hGn hmk hHlen hLab hMem hValid hpot hpot_le hpb_w hinfit hsubfit hhfit hfit
  rcases a with ⟨n, k, cap, maxSlots, m, G_off, W_V, H_sub, inId, subId, H,
    fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F, potBound⟩
  dsimp only at hGn hmk hHlen hLab hMem hValid hpot hpot_le hpb_w hinfit hsubfit hhfit hfit ⊢
  sep_step -- changed := 1
  sep_step -- tmp := 0
  sep_for (fun step (g : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
    ⟨[n, cap, pIn, pSub, pHit, pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, m, potBound + 1, g.1, 0, step],
      step ≤ potBound + 1 ∧ g.2.1.length = 4 ∧ (g.1 = 0 ∨ g.1 = 1) ∧
        ∃ Ft : List RawSpider,
          SpiderMem n k cap maxSlots g.2.2.1 g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.1
            g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2 Ft ∧
          RawForestValid G_off W_V H_sub m Ft ∧
          g.2.2.1.getD 1 0 + totalLeaves Ft ≤ potBound ∧
          (g.1 = 1 → step + totalLeaves Ft ≤ potBound) ∧
          (g.1 = 0 → RawForestLocalMin H_sub m Ft),
      (((potBound + 1 - step) * (spiderPruneStepCost n k cap m + 35) + 20 : ℕ) : ℤ),
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pHit g.2.1,
        Assn.list pMeta g.2.2.1, Assn.list pKind g.2.2.2.1, Assn.list pCen g.2.2.2.2.1,
        Assn.list pDeg g.2.2.2.2.2.1, Assn.list pSlot g.2.2.2.2.2.2.1,
        Assn.list pLCnt g.2.2.2.2.2.2.2.1, Assn.list pLTbl g.2.2.2.2.2.2.2.2.1,
        Assn.list pRLen g.2.2.2.2.2.2.2.2.2.1, Assn.list pRBuf g.2.2.2.2.2.2.2.2.2.2]⟩)
    with ⟨chgt, Ht, fMetat, sKindt, sCentert, sDegt, sSlott, leafCntt, leafTblt, rayLent, rayBuft⟩
  · have hHt_len : Ht.length = 4 := hinv_1
    have hchg01 : chgt = 0 ∨ chgt = 1 := hinv_2
    rcases hinv_3 with ⟨Ft, hMemt, hValidt, hpot_t, hdec_t, hloc_t⟩
    have h1 : (potBound + 1 - step) * (spiderPruneStepCost n k cap m + 35) =
        (potBound + 1 - (step + 1)) * (spiderPruneStepCost n k cap m + 35) +
          (spiderPruneStepCost n k cap m + 35) := by
      rw [show potBound + 1 - step = potBound + 1 - (step + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- if changed
    · have hch1 : chgt = 1 := by rcases hchg01 with h0 | h1'; exact (hcond h0).elim; exact h1'
      have htot_le : step + totalLeaves Ft ≤ potBound := hdec_t hch1
      sep_step from (⟨n, k, cap, maxSlots, m, G_off, W_V, H_sub, inId, subId, Ht,
          fMetat, sKindt, sCentert, sDegt, sSlott, leafCntt, leafTblt, rayLent, rayBuft, Ft, potBound⟩ : PruneArg)
        with hH'len hres01 hEx -- changed := pruneStepP(...)
      rcases hEx with ⟨F', hMem', hValid', hpot', hdec1, hloc0⟩
      sep_step -- tmp := 0
      exact ⟨F', hMem', hValid', hpot', fun h1' => by have := hdec1 h1'; wr_omega, fun h0' => (hloc0 h0').2⟩
    · sep_step -- skip
      exact ⟨Ft, hMemt, hValidt, hpot_t, fun h1' => by wr_omega, hloc_t⟩
  · sep_run
    rcases hinv_3 with ⟨Ft, hMemt, hValidt, hpot_t, hdec_t, hloc_t⟩
    have hch0 : chgt = 0 := by
      rcases hinv_2 with h0 | h1
      · exact h0
      · have := hdec_t h1; wr_omega
    exact ⟨Ft, hMemt, hValidt, hloc_t hch0, hpot_t⟩
  · simp only [spiderPruneCost, Nat.sub_zero]
    have h1 : (potBound + 1) * (spiderPruneStepCost n k cap m + 35) + (potBound + 1) * 9 ≤
        (potBound + 1) * (spiderPruneStepCost n k cap m + 45) := by
      have : (potBound + 1) * (spiderPruneStepCost n k cap m + 35) + (potBound + 1) * 9 =
          (potBound + 1) * (spiderPruneStepCost n k cap m + 44) := by ring
      rw [this]; exact Nat.mul_le_mul_left (potBound + 1) (by wr_omega)
    wr_omega
  · exact ⟨F, hMem, hValid, hpot, fun _ => by wr_omega, fun h => by wr_omega⟩

end MinorDecomp.Wall

