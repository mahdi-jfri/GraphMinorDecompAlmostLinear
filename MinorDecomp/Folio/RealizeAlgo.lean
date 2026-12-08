module

public import MinorDecomp.Folio.RealizeHelpersAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Scratch size needed for a single order `n` in `findRealizingGraphProg`:
`pU (n^2) + pV (n^2) + bits (n^2) + hMat (n^2) + rowBuf (maxRowBufLen a d) + rScr (a + 3n)`. -/
def realizeOrderScratch (a d n : ℕ) : ℕ :=
  n * n + n * n + n * n + n * n + maxRowBufLen a d + rowHasModelScratch a n

/-- Computable step cost upper bound for `findRealizingGraphProg` when a matching simple graph of
order `a ≤ n ≤ B` exists. Independent of `G`. -/
def findRealizingGraphCost (a d B : ℕ) : ℕ :=
  (B + 1 - a) * (gfFillPairsCost B + 20 * (B * B) +
    2 ^ (B * B) * (100 * (B * B) + 100 + checkGraphMatchesCost a d B +
      110 * (B * B) + 120 + gfOdomNextCost (B * B) + 120) + 180) + 250

/-- Word-RAM specification for Operation 1 (`findRealizingGraphProg`):
given a bound `B ≥ a` such that some simple graph `H₀` of order `a ≤ H₀.n ≤ B` matches,
returns `outPtr + H.encode.length` and writes a simple realizing graph `H` with `a ≤ H.n ≤ B`
matching `matchesFolio` (and `adjMat` if `checkAdj = 1`). `B` is purely a proof parameter! -/
def findRealizingGraphSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × (ℕ → ℕ → Bool) × List Bool × ℕ) where
  pre := fun (a, d, B, checkAdj, adjMat, vec, outCap) args => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch] ∧
      a ≤ B ∧ vec.length = numRows ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
      2 + 2 * (B * B) ≤ outCap ∧
      (∃ H₀ : Graph, H₀.IsSimple ∧ a ≤ H₀.n ∧ H₀.n ≤ B ∧
        (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H₀ else matchesFolio a d vec H₀) = true) ∧
      adjPtr + a * a < 2 ^ w ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + numRows < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      scratch + realizeOrderScratch a d B < 2 ^ w ∧
      B * B + 4 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧
      maxRowBufLen a d + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block outPtr outCap *
    Assn.block scratch (realizeOrderScratch a d B)
  post := fun (a, d, B, checkAdj, adjMat, vec, outCap) args endPtr => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ) (scratch : ℕ) (H : Graph),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch] ∧
      endPtr = outPtr + H.encode.length ∧
      H.IsSimple ∧ a ≤ H.n ∧ H.n ≤ B ∧
      (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (outCap - H.encode.length) *
    Assn.block scratch (realizeOrderScratch a d B)

/-- Single-order search procedure: tries all `2 ^ (allPairs n).length` simple graphs on `n`
vertices, writing the FIRST matching `H.encode` at `outPtr` and returning `outPtr + H.encode.length`
on hit, or returning `outPtr` on miss. -/
wram_def tryOrderNProg (fillP fillPairsP odomP fillBitsP checkP emitP : ℕ)
    (a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch) {
  K := a + d
  rowBufLen := 2 + 2 * K * K + 1 + 2 * K + a
  nn := n * n
  pU := scratch
  pV := pU + nn
  bits := pV + nn
  hMat := bits + nn
  rowBuf := hMat + nn
  rScr := rowBuf + rowBufLen
  E := fillPairsP(n, pU, pV)
  x := fillP(bits, E, 0)
  more := 1
  endPtr := outPtr
  while more == 1 {
    x := fillBitsP(n, E, pU, pV, bits, hMat)
    ok := checkP(a, n, hMat, checkAdj, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr)
    if ok == 1 {
      endPtr := emitP(n, E, pU, pV, bits, outPtr)
      more := 0
    } else {
      more := odomP(E, 2, bits)
      skip
    }
  }
  return endPtr
}

/-- **Operation 1 Word-RAM procedure** (Section 14):
unbounded search over `n = a, a + 1, …` calling `tryOrderNP` until a matching simple realizing
graph `H` is written at `outPtr` (`endPtr > outPtr`). Does NOT take `B` as an argument! -/
wram_def findRealizingGraphProg (tryOrderNP : ℕ)
    (a, d, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch) {
  n := a
  endPtr := outPtr
  while endPtr == outPtr {
    endPtr := tryOrderNP(a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch)
    n := n + 1
  }
  return endPtr
}

private lemma allPairs_len_le_sq (n : ℕ) : (allPairs n).length ≤ n * n := by
  unfold allPairs completeGraph
  have hgo : ∀ l : List ℕ, ((l.map fun u => (List.range n).filterMap fun v => if u < v then some (u, v) else none).flatten).length ≤
      l.length * n := by
    intro l; induction l with
    | nil => simp
    | cons u t ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hfm : ((List.range n).filterMap fun v => if u < v then some (u, v) else none).length ≤ n :=
        (List.length_filterMap_le ..).trans (by simp)
      wr_omega
  have := hgo (List.range n)
  simpa [List.length_range, Function.comp_def] using this

private lemma mem_allLists_r {base len : ℕ} {l : List ℕ} (h : l ∈ allLists base len) :
    l.length = len ∧ ∀ x ∈ l, x < base := by
  induction len generalizing l with
  | zero => simp [allLists] at h; subst h; simp
  | succ len ih =>
    simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨d, hd, t, ht, rfl⟩
    obtain ⟨hlen, hlt⟩ := ih ht
    exact ⟨by simp [hlen], fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd
      · exact hlt x hx⟩

def tryOrderNCost (a d n : ℕ) : ℕ :=
  gfFillPairsCost n + 20 * (n * n) +
    2 ^ (n * n) * (100 * (n * n) + 100 + checkGraphMatchesCost a d n +
      110 * (n * n) + 120 + gfOdomNextCost (n * n) + 100) + 120

def tryOrderNSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × (ℕ → ℕ → Bool) × List Bool × ℕ) where
  pre := fun (a, d, n, checkAdj, adjMat, vec, outCap) args => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ) (scratch : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch] ∧
      a ≤ n ∧ vec.length = numRows ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
      2 + 2 * (n * n) ≤ outCap ∧
      adjPtr + a * a < 2 ^ w ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + numRows < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      scratch + realizeOrderScratch a d n < 2 ^ w ∧
      n * n + 4 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧
      maxRowBufLen a d + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block outPtr outCap *
    Assn.block scratch (realizeOrderScratch a d n)
  post := fun (a, d, n, checkAdj, adjMat, vec, outCap) args endPtr => ⨆ (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (outPtr : ℕ) (scratch : ℕ) (oH : Option Graph),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch] ∧
      (match oH with
       | none => endPtr = outPtr ∧
           ∀ bits ∈ allLists 2 (allPairs n).length,
             (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n bits)
              else matchesFolio a d vec (graphOfBits n bits)) = false
       | some H => endPtr = outPtr + H.encode.length ∧ outPtr < endPtr ∧
           H.IsSimple ∧ H.n = n ∧
           (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true)⌝ *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    (match oH with
     | none => Assn.block outPtr outCap
     | some H => Assn.list outPtr H.encode * Assn.block (outPtr + H.encode.length) (outCap - H.encode.length)) *
    Assn.block scratch (realizeOrderScratch a d n)

set_option maxHeartbeats 1200000 in
theorem tryOrderN_meets {w : ℕ} {prog : Program} {f fillP fillPairsP odomP fillBitsP checkP emitP : ℕ}
    (hp : prog.procs[f]? = some (tryOrderNProg fillP fillPairsP odomP fillBitsP checkP emitP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hfp : Meets w prog fillPairsP ((gfFillPairsSpec w).withCost fun x _ => gfFillPairsCost x.1))
    (hodom : Meets w prog odomP ((gfOdomNextSpec w).withCost fun x _ => gfOdomNextCost x.1))
    (hfb : Meets w prog fillBitsP ((fillGraphFromBitsSpec w).withCost fun x _ => fillGraphFromBitsCost x.1))
    (hchk : Meets w prog checkP ((checkGraphMatchesSpec w).withCost fun x _ => checkGraphMatchesCost x.1 x.2.1 x.2.2.1.n))
    (hemit : Meets w prog emitP ((emitGraphFromBitsSpec w).withCost fun x _ => emitGraphFromBitsCost x.1)) :
    Meets w prog f ((tryOrderNSpec w).withCost fun x _ => tryOrderNCost x.1 x.2.1 x.2.2.1) := by
  sep_enter ⟨a, d, n, checkAdj, adjMat, vec, outCap⟩ with han hvecLen hca houtCap hadjW htblW hvecW houtW hscrW hnW hadW hmW hnrW
  wr_set numRows := (allCanonicalRowSpecs a d).length
  wr_set K := a + d
  wr_set rBufLen := maxRowBufLen a d
  wr_set E := (allPairs n).length
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hn2_w : n + 2 < 2 ^ w := by wr_nlinarith
  have hE_le : E ≤ n * n := allPairs_len_le_sq n
  have hmW_e : (a + d) * (a + d) * 2 + 4 < 2 ^ w := by unfold rBufLen maxRowBufLen at hmW; dsimp only at hmW; wr_omega
  have h2K_w : 2 * (a + d) < 2 ^ w := by unfold rBufLen maxRowBufLen at hmW; dsimp only at hmW; wr_omega
  have h2KK_w : 2 * (a + d) * (a + d) < 2 ^ w := by
    unfold rBufLen maxRowBufLen at hmW; dsimp only at hmW
    have : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
    wr_omega
  have hrbl_w : 2 + 2 * (a + d) * (a + d) + 1 + 2 * (a + d) + a < 2 ^ w := by
    unfold rBufLen maxRowBufLen at hmW; dsimp only at hmW
    have : 2 * (a + d) * (a + d) = 2 * ((a + d) * (a + d)) := by ring
    wr_omega
  have hrb_eq : 2 + 2 * K * K + 1 + 2 * K + a = rBufLen := by unfold rBufLen maxRowBufLen K; ring
  have hscr_split : Assn.block scratch (realizeOrderScratch a d n) =
      Assn.block scratch (n * n) *
      Assn.block (scratch + n * n) (n * n) *
      Assn.block (scratch + n * n + n * n) E *
      Assn.block (scratch + n * n + n * n + E) (n * n - E) *
      Assn.block (scratch + n * n + n * n + n * n) (n * n) *
      Assn.block (scratch + n * n + n * n + n * n + n * n) rBufLen *
      Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n) := by
    unfold realizeOrderScratch
    rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
    simp only [← Nat.add_assoc]
    have hbits_sp : Assn.block (scratch + n * n + n * n) (n * n) =
        Assn.block (scratch + n * n + n * n) E * Assn.block (scratch + n * n + n * n + E) (n * n - E) := by
      have h1 := Assn.block_add (scratch + n * n + n * n) E (n * n - E)
      rwa [show E + (n * n - E) = n * n by wr_omega] at h1
    rw [hbits_sp]
    simp only [Nat.add_assoc, mul_assoc]
    rfl
  have hscr_w' : scratch + (n * n + n * n + n * n + n * n + rBufLen + rowHasModelScratch a n) < 2 ^ w := hscrW
  have hrbW : scratch + n * n + n * n + n * n + n * n + rBufLen < 2 ^ w := by wr_omega
  sep_apply hscr_split
  refine se_unpack_block (pre := [Assn.list adjPtr (flatBoolMat a adjMat), Assn.list tblPtr (rowTable a d),
    Assn.list vecPtr (boolsToWords vec), Assn.block outPtr outCap,
    Assn.block scratch (n * n), Assn.block (scratch + n * n) (n * n)])
    (post := [Assn.block (scratch + n * n + n * n + E) (n * n - E),
      Assn.block (scratch + n * n + n * n + n * n) (n * n),
      Assn.block (scratch + n * n + n * n + n * n + n * n) rBufLen,
      Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n)])
    fun bits0 hbits0 => ?_
  sep_step -- K
  sep_step -- rowBufLen
  sep_step -- nn
  sep_step -- pU
  sep_step -- pV
  sep_step -- bits
  sep_step -- hMat
  sep_step -- rowBuf
  have hrbl_eq : rowBufLen = rBufLen := by rw [hrowBufLen]; exact hrb_eq
  have hrowBuf_w : rowBuf + rowBufLen < 2 ^ w := by rw [hrbl_eq, hrowBuf, hhMat, hbits, hpV]; wr_omega
  sep_step -- rScr
  have hrScr_eq : rowBuf + rowBufLen = scratch + n * n + n * n + n * n + n * n + rBufLen := by
    rw [hrbl_eq, hrowBuf, hhMat, hbits, hpV]
  sep_step from (n, n * n) -- E := fillPairsP(n, pU, pV)
  sep_step from (bits0, 0) -- x := fillP(bits, E, 0)
  have hall_len : (allLists 2 E).length = 2 ^ E := allLists_length 2 E
  have hall_pos : 0 < (allLists 2 E).length := by rw [hall_len]; exact Nat.pow_pos (by wr_omega)
  have hhead : (allLists 2 E)[0]'hall_pos = List.replicate E 0 := by
    have h0 := allLists_head (base := 2) (len := E) (by wr_omega)
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hall_pos, Option.some.injEq] at h0
    exact h0
  sep_apply (show Assn.list (scratch + n * n + n * n) (List.replicate bits0.length 0) =
      Assn.list (scratch + n * n + n * n) ((allLists 2 E).getD 0 []) by
    rw [hbits0, List.getD_eq_getElem _ _ hall_pos, hhead])
  sep_step -- more := 1
  sep_step -- endPtr := outPtr
  wr_set perBitCost := 100 * (n * n) + 100 + checkGraphMatchesCost a d n +
    110 * (n * n) + 120 + gfOdomNextCost (n * n) + 100
  have hfb_le : fillGraphFromBitsCost n ≤ 100 * (n * n) + 100 := by unfold fillGraphFromBitsCost; wr_nlinarith
  have hem_le : emitGraphFromBitsCost n ≤ 110 * (n * n) + 120 := by unfold emitGraphFromBitsCost; wr_nlinarith
  have hod_le : gfOdomNextCost E ≤ gfOdomNextCost (n * n) := by unfold gfOdomNextCost; wr_omega
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × Option Graph) =>
      let more := st.1; let idx := st.2.1; let end2 := st.2.2.1
      let x2 := st.2.2.2.1; let ok2 := st.2.2.2.2.1; let oH := st.2.2.2.2.2
      ⟨[a, d, n, checkAdj, adjPtr, numRows, tblPtr, vecPtr, outPtr, scratch,
        K, rBufLen, n * n, scratch, scratch + n * n, scratch + n * n + n * n,
        scratch + n * n + n * n + n * n, scratch + n * n + n * n + n * n + n * n,
        scratch + n * n + n * n + n * n + n * n + rBufLen, E, x2, more, end2, ok2],
       idx < 2 ^ E ∧ (more = 0 ∨ more = 1) ∧
         (more = 1 → oH = none ∧ end2 = outPtr ∧
           ∀ j < idx,
             (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n ((allLists 2 E).getD j []))
              else matchesFolio a d vec (graphOfBits n ((allLists 2 E).getD j []))) = false) ∧
         (more = 0 → match oH with
           | none => end2 = outPtr ∧
               ∀ j < 2 ^ E,
                 (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n ((allLists 2 E).getD j []))
                  else matchesFolio a d vec (graphOfBits n ((allLists 2 E).getD j []))) = false
           | some H => end2 = outPtr + H.encode.length ∧ outPtr < end2 ∧
               H.IsSimple ∧ H.n = n ∧
               (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H) = true),
       (if more = 1 then (2 ^ E - idx) * perBitCost else 0) + 30,
       [Assn.list adjPtr (flatBoolMat a adjMat),
        Assn.list tblPtr (rowTable a d),
        Assn.list vecPtr (boolsToWords vec),
        (match oH with
         | none => Assn.block outPtr outCap
         | some H => Assn.list outPtr H.encode * Assn.block (outPtr + H.encode.length) (outCap - H.encode.length)),
        Assn.list scratch ((allPairs n).map Prod.fst),
        Assn.block (scratch + E) (n * n - E),
        Assn.list (scratch + n * n) ((allPairs n).map Prod.snd),
        Assn.block (scratch + n * n + E) (n * n - E),
        Assn.list (scratch + n * n + n * n) ((allLists 2 E).getD idx []),
        Assn.block (scratch + n * n + n * n + E) (n * n - E),
        Assn.block (scratch + n * n + n * n + n * n) (n * n),
        Assn.block (scratch + n * n + n * n + n * n + n * n) rBufLen,
        Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n)]⟩)
    (fun st => if st.1 = 1 then 2 ^ E - st.2.1 else 0)
    from (1, 0, outPtr, 0, 0, none)
    with ⟨more, idx, end2, x2, ok2, oH⟩
  · have hm1 : more = 1 := by wr_omega
    obtain ⟨hoH, hend2, hprev_f⟩ := hinv_2 hm1
    subst more oH end2
    wr_set curB := (allLists 2 E).getD idx []
    have hcur_eq : curB = (allLists 2 E)[idx]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hcur_mem : curB ∈ allLists 2 E := by rw [hcur_eq]; exact List.getElem_mem _
    have hcur_len : curB.length = E := (mem_allLists_r hcur_mem).1
    have hcur_lt : ∀ x ∈ curB, x < 2 := (mem_allLists_r hcur_mem).2
    wr_set curH := graphOfBits n curB
    sep_step from (n, curB) -- fillBitsP
    have hrscr_curW : scratch + n * n + n * n + n * n + n * n + rBufLen + rowHasModelScratch a curH.n < 2 ^ w := by
      change scratch + n * n + n * n + n * n + n * n + rBufLen + rowHasModelScratch a n < 2 ^ w; wr_omega
    have ha_curH : a ≤ curH.n := by change a ≤ n; wr_omega
    have hcurH_sq : scratch + n * n + n * n + n * n + curH.n * curH.n < 2 ^ w := by
      change scratch + n * n + n * n + n * n + n * n < 2 ^ w; wr_omega
    have hcurH_w : curH.n + 2 < 2 ^ w := by change n + 2 < 2 ^ w; wr_omega
    sep_apply (show Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n) =
        Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a curH.n) from rfl)
    sep_step from (a, d, curH, checkAdj, adjMat, vec) -- checkP
    sep_apply (show Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a curH.n) =
        Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n) from rfl)
    sep_step -- if ok == 1
    · have hcur_ok : (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH) = true := by
        have h1 : (if (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH) then 1 else 0) = 1 := by wr_omega
        cases h : (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH)
        · rw [h] at h1; simp at h1
        · rfl
      have hcur_enc_le : curH.encode.length ≤ outCap := by
        have hm_le : curH.m ≤ E := by
          have := (graphOfBitsPrefix_full n curB).symm
          have h1 : curH.edges = (graphOfBitsPrefix n curB E).edges := congrArg Graph.edges this
          change curH.edges.length ≤ E
          rw [h1]; exact (List.length_filterMap_le ..).trans (by simp [E])
        have := graph_encode_len_r curH; wr_omega
      have hcur_enc_pos : 0 < curH.encode.length := by have := graph_encode_len_r curH; wr_omega
      sep_step from (n, curB, outCap) -- endPtr := emitP(...)
      sep_apply (Assn.list_le_block (flatAdjMat_length curH))
      sep_step -- more := 0
      refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (0, idx, endPtr, 0, ok, some curH)) le_rfl)
      dsimp only
      have hmeas : (if (0 : ℕ) = 1 then 2 ^ E - idx else 0) < (if (1 : ℕ) = 1 then 2 ^ E - idx else 0) := by
        simp only [↓reduceIte, zero_ne_one]; wr_omega
      have hfact_ok : idx < 2 ^ E ∧ (0 = 0 ∨ 0 = 1) ∧
          (0 = 1 → some curH = none ∧ endPtr = outPtr ∧
            ∀ j < idx,
              (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n ((allLists 2 E).getD j []))
               else matchesFolio a d vec (graphOfBits n ((allLists 2 E).getD j []))) = false) ∧
          (0 = 0 → endPtr = outPtr + curH.encode.length ∧ outPtr < endPtr ∧
            curH.IsSimple ∧ curH.n = n ∧
            (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH) = true) :=
        ⟨by wr_omega, Or.inl rfl, fun h => absurd h (by wr_omega),
         fun _ => ⟨by dsimp only [curH]; wr_omega, by dsimp only [curH] at hcur_enc_pos ⊢; wr_omega,
           graphOfBits_isSimple n curB, rfl, hcur_ok⟩⟩
      have hnat_mul : perBitCost ≤ (2 ^ E - idx) * perBitCost := Nat.le_mul_of_pos_left _ (by wr_omega)
      have hmulZ : (perBitCost : ℤ) ≤ (((2 ^ E - idx) * perBitCost : ℕ) : ℤ) := Int.ofNat_le.mpr hnat_mul
      sep_entail
      · rw [mul_comm]
        refine Assn.mul_le_mul_of_le
          (show Assn.block (scratch + n * n + n * n + n * n) (curH.n * curH.n) ≤
                Assn.block (scratch + n * n + n * n + n * n) (n * n) from le_rfl)
          (Assn.credits_le_gc ?_)
        simp only [↓reduceIte, zero_ne_one]
        have hch : checkGraphMatchesCost a d curH.n = checkGraphMatchesCost a d n := rfl
        rw [hch]; dsimp only [perBitCost] at hmulZ; push_cast at hmulZ ⊢; wr_omega
      · exact hfact_ok.2.2.2
    · have hcur_f : (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH) = false := by
        have h0 : (if (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH) then 1 else 0) ≠ 1 := by wr_omega
        cases h : (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat curH else matchesFolio a d vec curH)
        · rfl
        · rw [h] at h0; simp at h0
      sep_apply (Assn.list_le_block (flatAdjMat_length curH))
      sep_step from (E, 2, curB) -- more := odomP(E, 2, bits)
      have hod := odomNext_allLists (base := 2) (len := E) (by wr_omega) idx (by wr_omega)
      rw [← hcur_eq] at hod
      rcases ‹(more = 1 ∧ ∃ nxt, odomNext 2 E curB = some nxt) ∨
        (more = 0 ∧ odomNext 2 E curB = none)› with ⟨h1, nxt, hnxt⟩ | ⟨h0, hnone⟩
      · have hidx1 : idx + 1 < 2 ^ E := by
          rw [hod] at hnxt; by_contra hge
          have : (allLists 2 E)[idx + 1]? = none := List.getElem?_eq_none (by wr_omega)
          rw [this] at hnxt; simp at hnxt
        have hnxt_eq : (odomNext 2 E curB).getD curB = (allLists 2 E).getD (idx + 1) [] := by
          rw [hod, List.getElem?_eq_getElem (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]; rfl
        sep_apply (congrArg (Assn.list (scratch + n * n + n * n)) hnxt_eq)
        subst h1
        sep_step -- skip
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (1, idx + 1, outPtr, 0, ok, none)) le_rfl)
        dsimp only
        have hfact_next : 1 = 1 → (none : Option Graph) = none ∧ outPtr = outPtr ∧
            ∀ j < idx + 1,
              (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n ((allLists 2 E).getD j []))
               else matchesFolio a d vec (graphOfBits n ((allLists 2 E).getD j []))) = false := by
          refine fun _ => ⟨rfl, rfl, fun j hj => ?_⟩
          by_cases hje : j = idx
          · subst hje; exact hcur_f
          · exact hprev_f j (by wr_omega)
        have hnat_diff : (2 ^ E - idx) * perBitCost = perBitCost + (2 ^ E - (idx + 1)) * perBitCost := by
          rw [show 2 ^ E - idx = 1 + (2 ^ E - (idx + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
        have hdiffZ : (((2 ^ E - idx) * perBitCost : ℕ) : ℤ) =
            (perBitCost : ℤ) + (((2 ^ E - (idx + 1)) * perBitCost : ℕ) : ℤ) := by exact_mod_cast hnat_diff
        sep_entail
        · rw [mul_comm]
          refine Assn.mul_le_mul_of_le
            (show Assn.block (scratch + n * n + n * n + n * n) (curH.n * curH.n) ≤
                  Assn.block (scratch + n * n + n * n + n * n) (n * n) from le_rfl)
            (Assn.credits_le_gc ?_)
          simp only [↓reduceIte]
          have hch : checkGraphMatchesCost a d curH.n = checkGraphMatchesCost a d n := rfl
          rw [hch]; dsimp only [perBitCost] at hdiffZ; push_cast at hdiffZ ⊢; wr_omega
      · have hidx_end : idx = 2 ^ E - 1 := by
          rw [hod] at hnone; have := List.getElem?_eq_none_iff.mp hnone; wr_omega
        have hgd : (odomNext 2 E curB).getD curB = curB := by rw [hnone]; rfl
        sep_apply (congrArg (Assn.list (scratch + n * n + n * n)) hgd)
        subst h0
        sep_step -- skip
        refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (0, idx, outPtr, 0, ok, none)) le_rfl)
        dsimp only
        have hfact_end : 0 = 0 → outPtr = outPtr ∧
            ∀ j < 2 ^ E,
              (if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat (graphOfBits n ((allLists 2 E).getD j []))
               else matchesFolio a d vec (graphOfBits n ((allLists 2 E).getD j []))) = false := by
          refine fun _ => ⟨rfl, fun j hj => ?_⟩
          by_cases hje : j = idx
          · subst hje; exact hcur_f
          · exact hprev_f j (by wr_omega)
        have hnat_mul : perBitCost ≤ (2 ^ E - idx) * perBitCost := Nat.le_mul_of_pos_left _ (by wr_omega)
        have hmulZ : (perBitCost : ℤ) ≤ (((2 ^ E - idx) * perBitCost : ℕ) : ℤ) := Int.ofNat_le.mpr hnat_mul
        sep_entail
        · rw [mul_comm]
          refine Assn.mul_le_mul_of_le
            (show Assn.block (scratch + n * n + n * n + n * n) (curH.n * curH.n) ≤
                  Assn.block (scratch + n * n + n * n + n * n) (n * n) from le_rfl)
            (Assn.credits_le_gc ?_)
          simp only [↓reduceIte, zero_ne_one]
          have hch : checkGraphMatchesCost a d curH.n = checkGraphMatchesCost a d n := rfl
          rw [hch]; dsimp only [perBitCost] at hmulZ; push_cast at hmulZ ⊢; wr_omega
  · have hm0 : more = 0 := by wr_omega
    have hcur_len_end : ((allLists 2 E).getD idx []).length = E := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (mem_allLists_r (List.getElem_mem _)).1
    have hrepack_scr :
        Assn.list scratch ((allPairs n).map Prod.fst) *
        Assn.block (scratch + E) (n * n - E) *
        Assn.list (scratch + n * n) ((allPairs n).map Prod.snd) *
        Assn.block (scratch + n * n + E) (n * n - E) *
        Assn.list (scratch + n * n + n * n) ((allLists 2 E).getD idx []) *
        Assn.block (scratch + n * n + n * n + E) (n * n - E) *
        Assn.block (scratch + n * n + n * n + n * n) (n * n) *
        Assn.block (scratch + n * n + n * n + n * n + n * n) rBufLen *
        Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n) ≤
        Assn.block scratch (realizeOrderScratch a d n) := by
      rw [hscr_split]
      have hpU_b : Assn.list scratch ((allPairs n).map Prod.fst) * Assn.block (scratch + E) (n * n - E) ≤
          Assn.block scratch (n * n) := by
        calc Assn.list scratch ((allPairs n).map Prod.fst) * Assn.block (scratch + E) (n * n - E)
            ≤ Assn.block scratch E * Assn.block (scratch + E) (n * n - E) :=
              Assn.mul_le_mul_of_le (Assn.list_le_block (by simp [E])) le_rfl
          _ = Assn.block scratch (E + (n * n - E)) := (Assn.block_add ..).symm
          _ = Assn.block scratch (n * n) := by rw [Nat.add_sub_of_le hE_le]
      have hpV_b : Assn.list (scratch + n * n) ((allPairs n).map Prod.snd) * Assn.block (scratch + n * n + E) (n * n - E) ≤
          Assn.block (scratch + n * n) (n * n) := by
        calc Assn.list (scratch + n * n) ((allPairs n).map Prod.snd) * Assn.block (scratch + n * n + E) (n * n - E)
            ≤ Assn.block (scratch + n * n) E * Assn.block (scratch + n * n + E) (n * n - E) :=
              Assn.mul_le_mul_of_le (Assn.list_le_block (by simp [E])) le_rfl
          _ = Assn.block (scratch + n * n) (E + (n * n - E)) := (Assn.block_add ..).symm
          _ = Assn.block (scratch + n * n) (n * n) := by rw [Nat.add_sub_of_le hE_le]
      have hbits_b : Assn.list (scratch + n * n + n * n) ((allLists 2 E).getD idx []) ≤
          Assn.block (scratch + n * n + n * n) E := Assn.list_le_block hcur_len_end
      have h123 : (Assn.list scratch ((allPairs n).map Prod.fst) * Assn.block (scratch + E) (n * n - E)) *
          (Assn.list (scratch + n * n) ((allPairs n).map Prod.snd) * Assn.block (scratch + n * n + E) (n * n - E)) *
          Assn.list (scratch + n * n + n * n) ((allLists 2 E).getD idx []) ≤
          Assn.block scratch (n * n) * Assn.block (scratch + n * n) (n * n) * Assn.block (scratch + n * n + n * n) E :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hpU_b hpV_b) hbits_b
      have hstep : _ ≤ Assn.block scratch (n * n) * Assn.block (scratch + n * n) (n * n) *
          Assn.block (scratch + n * n + n * n) E *
          Assn.block (scratch + n * n + n * n + E) (n * n - E) *
          Assn.block (scratch + n * n + n * n + n * n) (n * n) *
          Assn.block (scratch + n * n + n * n + n * n + n * n) rBufLen *
          Assn.block (scratch + n * n + n * n + n * n + n * n + rBufLen) (rowHasModelScratch a n) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h123 le_rfl) le_rfl) le_rfl) le_rfl
      simpa only [mul_assoc] using hstep
    sep_apply hrepack_scr
    sep_step -- return endPtr
    · have hres := hinv_3 hm0
      cases oH with
      | none =>
        refine ⟨hres.1, fun bits hbits => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbits
        have := hres.2 j (by rw [← hall_len]; exact hj)
        rwa [List.getD_eq_getElem _ _ hj] at this
      | some H => exact hres
  · unfold tryOrderNCost
    have hpow_le : 2 ^ E ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by wr_omega) hE_le
    have hmul_bit : 2 ^ E * perBitCost ≤ 2 ^ (n * n) * perBitCost := Nat.mul_le_mul_right _ hpow_le
    have hmulZ : ((2 ^ E * perBitCost : ℕ) : ℤ) ≤ ((2 ^ (n * n) * perBitCost : ℕ) : ℤ) := Int.ofNat_le.mpr hmul_bit
    dsimp only [perBitCost] at hmulZ ⊢
    rw [hbits0, Nat.sub_zero]; push_cast at hmulZ ⊢; wr_omega
  · exact fun _ => ⟨rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩

/-- Deterministic linkable module for Operation 1 (`RealizeAlgo`). -/
def realizeMod : Module String := ⟨[
  ("rm_specToRow", fun idx => specToConcreteRowProg (idx "copy")),
  ("rm_fillGraphFromBits", fun idx => fillGraphFromBitsProg (idx "fill")),
  ("rm_emitGraphFromBits", fun _ => emitGraphFromBitsProg),
  ("rm_scanRowTable", fun idx => scanRowTableProg (idx "rm_specToRow") (idx "rm_rowHasModel")),
  ("rm_checkGraphMatches", fun idx => checkGraphMatchesProg (idx "rm_scanRowTable")),
  ("rm_tryOrderN", fun idx => tryOrderNProg (idx "fill") (idx "gfFillPairs")
    (idx "gfOdomNext") (idx "rm_fillGraphFromBits") (idx "rm_checkGraphMatches") (idx "rm_emitGraphFromBits")),
  ("rm_findRealizingGraph", fun idx => findRealizingGraphProg (idx "rm_tryOrderN"))
]⟩

theorem realizeMod_noRand : realizeMod.NoRand := by
  unfold realizeMod; wram_no_rand

end MinorDecomp
