module

public import MinorDecomp.Lean.LocalSearchWlLoop
import MinorDecomp.Wram.FastArithHook

/-!
# The program of Korhonen's Lemma 7.2

Lemma 7.2 (`lem:algffwl`): given `A ⊆ E(G)` and `k`, in time
`2^{O(λ(A))} · rank(G)² · |A|`, either conclude that `A` is `k`-well-linked, or return a
bipartition `(B₁, B₂)` of `A` with `λ(B₁) < min(λ(A), k)` and `λ(B₂) < λ(A)` such that `B̄₁` and
`B̄₂` are linked into `Ā`.

The program `lsWl` builds `G*` and the search areas once (`lsPrep`), runs the search over the
sums (`lsWlLoop`), and clears the vertex marks of the store (`hgClearMarks`). It returns `1` with
the flags of `B₁` at `fP` (see `LsWlOut`), or `0` when `A` is `k`-well-linked.

Its cost `lsWlCost` is that of at most `(min(λ(A), k) + λ(A)) · min(λ(A), k)` searches of
Lemma 7.1 on the same `G*`, so it is at most `4 (λ(A) + 1)² · lsBipCost` (`lsWlCost_le`), which
is `2^{O(λ(A))} · rank(G)² · |A|` by `lsBipCost_le`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Cost -/

/-- A bound on the cost of one run of `lsBipCore` on the `G*` of `A`. -/
def lsWlCoreBound (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ :=
  lsSearchCost (lsSumInc G A) (lsSumSq G A) (G.lam A.toFinset) + lsFlagsCost G A +
    700 * lsSumInc G A + 500

/-- The cost of `lsWl`. -/
def lsWlCost (G : HGraph ℕ ℕ) (A : List ℕ) (k : ℕ) : ℕ :=
  350 * lsCliqWork G A +
    ((min (G.lam A.toFinset) k + G.lam A.toFinset) *
      (min (G.lam A.toFinset) k * (lsWlCoreBound G A + 60) + 70) + 40) +
    1500 * lsSumInc G A + 2000

lemma lsLoopCost_le {S : HGState} {A : List ℕ} {H : Graph} {β k B : ℕ}
    (h : lsCoreCost S A H β ≤ B) :
    lsLoopCost S A H β k ≤ (min β k + β) * (min β k * (B + 60) + 70) + 40 := by
  unfold lsLoopCost lsLoopStep lsRowCost lsRowStep
  have h1 : min β k * (lsCoreCost S A H β + 60) ≤ min β k * (B + 60) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : (min β k + β) * (min β k * (lsCoreCost S A H β + 60) + 30 + 40) ≤
      (min β k + β) * (min β k * (B + 60) + 70) := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

/-- Lemma 7.2 costs at most `4 (λ(A) + 1)²` times Lemma 7.1. -/
lemma lsWlCost_le (G : HGraph ℕ ℕ) (A : List ℕ) (k : ℕ) :
    lsWlCost G A k ≤ 4 * (G.lam A.toFinset + 1) * (G.lam A.toFinset + 1) * lsBipCost G A := by
  unfold lsWlCost
  wr_set β := G.lam A.toFinset
  wr_set X := lsBipCost G A
  have hX : lsWlCoreBound G A + 60 ≤ X := by
    simp only [X, lsBipCost, lsWlCoreBound]; wr_omega
  have hX2 : 350 * lsCliqWork G A + 1500 * lsSumInc G A + 2000 ≤ X := by
    simp only [X, lsBipCost]; wr_omega
  have hm : min β k ≤ β := min_le_left _ _
  have h1 : min β k * (lsWlCoreBound G A + 60) + 70 ≤ (β + 1) * X := by
    have := Nat.mul_le_mul hm hX
    have e : (β + 1) * X = β * X + X := by ring
    wr_omega
  have h2 : (min β k + β) * (min β k * (lsWlCoreBound G A + 60) + 70) ≤
      (2 * (β + 1)) * ((β + 1) * X) := Nat.mul_le_mul (by wr_omega) h1
  have e2 : (2 * (β + 1)) * ((β + 1) * X) = 2 * ((β + 1) * (β + 1) * X) := by ring
  have e4 : 4 * (β + 1) * (β + 1) * X = 4 * ((β + 1) * (β + 1) * X) := by ring
  have hP : X ≤ (β + 1) * (β + 1) * X := Nat.le_mul_of_pos_left _ (by positivity)
  wr_omega

/-! ## The program -/

/-- Lemma 7.2: build `G*`, search over the sums, and clear the vertex marks. Return `1` with the
flags of `B₁` at `fP`, or `0` when `A` is `k`-well-linked. -/
wram_def lsWl (prepP loopP clearP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP, kk, fP) {
  h2 := prepP(descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP)
  n := mem[outHdr]
  beta := mem[outHdr + 1]
  m := mem[gBuf + 1]
  digP := h2 + beta
  mA := digP + beta
  mB := mA + n
  mV := mB + n
  cP := mV + n
  h := cP + n
  b := tankP + n + 1
  mm := m + m
  e := b + mm
  r := loopP(h2, digP, beta, mA, mB, mV, tankP, b, e, n, kk, h, descP, aPtr, aLen, cP, fP)
  x := clearP(descP, vOut, n)
  return r
}

/-- The spec of `lsWl`. The input is `(L, S, A, vOut, bdOut, gEsBuf, F, k)`: the stored
hypergraph, the list `A`, the old contents of the buffers, and `k`. The pre asks for a valid store,
a list `A` of distinct hyperedges, and buffers and a tank large enough for the `G*` of `A`. The
post keeps the store, `A` and the flags. -/
def lsWlSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, A, vOut, bdOut, gEsBuf, F, k) args =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (gBuf : ℕ) (g0 : ℕ) (g1 : ℕ) (tankP : ℕ) (fP : ℕ),
      let sumInc := lsSumInc S.toHGraph A
      let sumSq := lsSumSq S.toHGraph A
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP, k, fP] ∧
        S.Valid ∧ A.Nodup ∧ (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧ 2 * sumSq ≤ gEsBuf.length ∧
        F.length = A.length ∧ A.length + sumInc + 2 < 2 ^ w ∧ 15 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        aPtr + A.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        gBuf + 2 + gEsBuf.length < 2 ^ w ∧
        tankP + (sumInc + 1 + 4 * sumSq + (20 * sumInc + 5 + 0)) < 2 ^ w⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      (gBuf ↦ g0) * (gBuf + 1 ↦ g1) * Assn.list (gBuf + 2) gEsBuf *
      Assn.tank tankP (sumInc + 1 + 4 * sumSq + (20 * sumInc + 5 + 0)) * Assn.list fP F
  post := fun (L, S, A, _vOut, _bdOut, _gEsBuf, _F, k) args r =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (gBuf : ℕ) (tankP : ℕ) (fP : ℕ)
      (F' : List ℕ),
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP, k, fP] ∧
        F'.length = A.length ∧
        (r = 1 → LsWlOut S.toHGraph A F' k) ∧
        (r ≠ 1 → r = 0 ∧ S.toHGraph.IsKWellLinked k A.toFinset)⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list fP F'

theorem lsWl_meets {w : ℕ} {p : Program} {f prepP loopP clearP : ℕ}
    (hp : p.procs[f]? = some (lsWl prepP loopP clearP))
    (hprep : Meets w p prepP ((lsPrepSpec w).withCost fun x _ =>
      350 * lsCliqWork x.2.1.toHGraph x.2.2.1 + 40 * lsSumInc x.2.1.toHGraph x.2.2.1 + 900))
    (hloop : Meets w p loopP ((lsWlLoopSpec w).withCost fun x _ =>
      lsLoopCost x.1.S x.1.A x.1.H x.1.I.length x.2))
    (hclear : Meets w p clearP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40)) :
    Meets w p f ((lsWlSpec w).withCost fun x _ => lsWlCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2) := by
  sep_enter ⟨L, S, A, vOut, bdOut, gEsBuf, F, k⟩ with hV hndA hAsub hcapVOut hcapBOut hcapG
    hlF hfitA hw15 hdesc hvD hvM heH hiV heiN haP hvOutP hbdOutP hhdrP hgP htankP
  sep_step from (L, S, A, vOut, bdOut, gEsBuf, 0)
  have hout : LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen := by assumption
  have hh2 : h2 = tankP + vLen + 1 +
      ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
      ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) := by assumption
  rw [← hh2]
  sep_apply (ls_encode_split gBuf (lsPrimalGraph S vMark A vLen))
  sep_step
  sep_step
  sep_step
  subst hm
  have hset := lsSetting_of_primal hV hAsub hout
  have hbdle : bdLen ≤ bdOut'.length := hout.len_bdOut ▸ hout.bdLen_le
  have hIlen := length_lsBdNums (vMark := vMark) hbdle
  have hbd : bdLen ≤ vLen := hout.bdLen_eq ▸ hout.vLen_eq ▸ lam_le_card_edgeVerts _ _
  have hvL : vLen ≤ lsSumInc S.toHGraph A :=
    hout.vLen_eq ▸ card_edgeVerts_le_sumInc S.toHGraph hndA
  have hmle : (lsPrimalGraph S vMark A vLen).m ≤ lsSumSq S.toHGraph A := hout.m_le
  have hfsv : Flow.flowSpace vLen = 14 * vLen + 5 := rfl
  have hfit : h2 + bdLen + bdLen + vLen + vLen + vLen + vLen + (14 * vLen + 5) < 2 ^ w := by
    rw [hh2]; wr_omega
  have hrepl : (List.replicate vLen 0).length = (lsPrimalGraph S vMark A vLen).n := by
    simp [lsPrimalGraph_n]
  have hreplD : (List.replicate bdLen 0).length = (lsBdNums vMark bdOut' bdLen).length := by
    simp [hIlen]
  have hI1 : (lsBdNums vMark bdOut' bdLen).length + 1 < 2 ^ w := by wr_omega
  have hhf : h2 + bdLen + bdLen + vLen + vLen + vLen + vLen +
      Flow.flowSpace (lsPrimalGraph S vMark A vLen).n < 2 ^ w := hfit
  have hvlt : ∀ v ∈ vOut'.take vLen, v < S.capV := fun v hv =>
    ls_lt_capV_of_mem_edgeVerts hV hAsub (hout.v_set ▸ List.mem_toFinset.mpr hv)
  have hvLe : vLen ≤ vOut'.length := hout.len_vOut ▸ hout.vLen_le
  have hmout := hout.mark_out
  have hlenM := hout.len_vMark
  have hvOutP' : vOutP + vOut'.length < 2 ^ w := hout.len_vOut ▸ hvOutP
  have hcs := lsSearchCost_mono (β := bdLen) hvL hmle
  have hlam : S.toHGraph.lam A.toFinset = bdLen := hout.bdLen_eq.symm
  have hcore : lsCoreCost S A (lsPrimalGraph S vMark A vLen) bdLen ≤ lsWlCoreBound S.toHGraph A := by
    unfold lsCoreCost lsWlCoreBound
    rw [hlam, lsPrimalGraph_n]
    wr_omega
  have hlc := lsLoopCost_le (k := k) hcore
  have hcost : (lsWlCost S.toHGraph A k : ℤ) - (350 * lsCliqWork S.toHGraph A +
      40 * lsSumInc S.toHGraph A + 900 : ℕ) - 200 -
      (lsLoopCost S A (lsPrimalGraph S vMark A vLen) (lsBdNums vMark bdOut' bdLen).length k : ℕ) -
      (40 * vLen + 40 : ℕ) ≥ 0 := by
    have hN : 350 * lsCliqWork S.toHGraph A + 40 * lsSumInc S.toHGraph A + 900 + 200 +
        lsLoopCost S A (lsPrimalGraph S vMark A vLen) bdLen k + (40 * vLen + 40) ≤
        lsWlCost S.toHGraph A k := by
      unfold lsWlCost
      rw [hlam]
      wr_omega
    rw [hIlen]
    wr_omega
  have hβI : (lsBdNums vMark bdOut' bdLen).length = S.toHGraph.lam A.toFinset := by
    rw [hIlen, hlam]
  have hI2 : (lsBdNums vMark bdOut' bdLen).length + (lsBdNums vMark bdOut' bdLen).length + 1 <
      2 ^ w := by
    rw [hIlen]; unfold lsSumInc at hvL; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [show Flow.flowSpace vLen = Flow.flowSpace (lsPrimalGraph S vMark A vLen).n from rfl]
  sep_step from ((⟨L, S, vMark, A, lsPrimalGraph S vMark A vLen, lsBdNums vMark bdOut' bdLen,
    List.replicate bdLen 0, List.replicate vLen 0, List.replicate vLen 0, List.replicate vLen 0,
    List.replicate vLen 0, F, R'⟩ : LsWlIn), k)
  sep_step from (L, S, vMark, vOut', vLen)
  sep_step

end MinorDecomp
