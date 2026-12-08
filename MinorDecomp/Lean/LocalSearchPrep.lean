module

public import MinorDecomp.Lean.LocalSearchBdIdx
import MinorDecomp.Wram.FastArithHook

/-!
# Building the primal graph and the work areas (for Korhonen, Lemmas 7.1 and 7.2)

Both Lemma 7.1 (`lem:algffwlpre`) and Lemma 7.2 (`lem:algffwl`) start
by building the primal graph `G*` of `A` and the numbers of `bd(A)`. The program `lsPrep` does
this: it runs `lsPrimal`, then cuts from the tank after `G*` the areas of the search (the boundary
numbers, the digits, four mark arrays and the work area of the flow), and fills the first with
`lsBdIdx`.

The areas lie at `h₂`, the address that `lsPrimal` returns, in this order: the numbers `I`
(`β = λ(A)` words), the digits (`β`), the marks `mA, mB, mV, cM` (`n = |V(A)|` each), and the work
area (`14 n + 5`). All of them fit in a tank of `20 Σ_{e ∈ A} |V(e)| + 5` words, since
`β ≤ n ≤ Σ_{e ∈ A} |V(e)|`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- `Σ_{e ∈ A} |V(e)|`. -/
def lsSumInc (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ := (A.map fun e => (G.inc e).card).sum

/-- `Σ_{e ∈ A} |V(e)|²`. -/
def lsSumSq (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ := (A.map fun e => lsSq (G.inc e).card).sum

lemma lsPrimalGraph_n (S : HGState) (vMark A : List ℕ) (nV : ℕ) :
    (lsPrimalGraph S vMark A nV).n = nV := rfl

lemma card_edgeVerts_le_sumInc (G : HGraph ℕ ℕ) {A : List ℕ} (hA : A.Nodup) :
    (G.edgeVerts A.toFinset).card ≤ lsSumInc G A := by
  unfold HGraph.edgeVerts lsSumInc
  refine le_trans Finset.card_biUnion_le (le_of_eq ?_)
  rw [List.sum_toFinset _ hA]

lemma lam_le_card_edgeVerts (G : HGraph ℕ ℕ) (A : Finset ℕ) :
    G.lam A ≤ (G.edgeVerts A).card := by
  unfold HGraph.lam HGraph.bd
  refine le_trans (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card ?_)
  intro v hv
  obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hv
  exact HGraph.mem_edgeVerts.mpr ⟨e, (Finset.mem_inter.mp he).1, hve⟩

lemma ls_mem_edgeVerts_of_mem_bd {G : HGraph ℕ ℕ} {A : Finset ℕ} {v : ℕ} (hv : v ∈ G.bd A) :
    v ∈ G.edgeVerts A := by
  unfold HGraph.bd at hv
  obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp (Finset.mem_inter.mp hv).1
  exact HGraph.mem_edgeVerts.mpr ⟨e, (Finset.mem_inter.mp he).1, hve⟩

lemma ls_lt_capV_of_mem_edgeVerts {S : HGState} (hV : S.Valid) {A : List ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) {v : ℕ} (hv : v ∈ S.toHGraph.edgeVerts A.toFinset) :
    v < S.capV := by
  obtain ⟨e, he, hve⟩ := HGraph.mem_edgeVerts.mp hv
  have ⟨_, _, hlt, hmem⟩ := lsEdge_facts hV (hA e (List.mem_toFinset.mp he))
  obtain ⟨s, hs, rfl⟩ := (hmem v).mp hve
  exact hlt s hs

/-- The search areas, cut from a list of zeros. -/
lemma ls_carve (a β n f : ℕ) :
    Assn.list a (List.replicate (β + β + n + n + n + n + f) 0) =
      Assn.list a (List.replicate β 0) * Assn.list (a + β) (List.replicate β 0) *
        Assn.list (a + β + β) (List.replicate n 0) *
        Assn.list (a + β + β + n) (List.replicate n 0) *
        Assn.list (a + β + β + n + n) (List.replicate n 0) *
        Assn.list (a + β + β + n + n + n) (List.replicate n 0) *
        Assn.list (a + β + β + n + n + n + n) (List.replicate f 0) := by
  simp only [List.replicate_add, Assn.list_append, List.length_replicate, List.length_append,
    ← add_assoc, mul_assoc]

/-- Build `G*` and the numbers of `bd(A)`, and lay out the search areas after `G*`. Return the
address of the areas. -/
wram_def lsPrep (primalP bdIdxP : ℕ) (descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP) {
  h2 := primalP(descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP)
  beta := mem[outHdr + 1]
  x := bdIdxP(descP, bdOut, beta, h2)
  return h2
}

/-- The pre of `lsPrep` is that of `lsPrimal`, with a tank that also holds the search areas and
`R` more words. -/
def lsPrepSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, A, vOut, bdOut, gEsBuf, R) args =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (gBuf : ℕ) (g0 : ℕ) (g1 : ℕ) (tankP : ℕ),
      let sumInc := lsSumInc S.toHGraph A
      let sumSq := lsSumSq S.toHGraph A
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP] ∧
        S.Valid ∧ A.Nodup ∧ (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧ 2 * sumSq ≤ gEsBuf.length ∧
        A.length + sumInc + 2 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        aPtr + A.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        gBuf + 2 + gEsBuf.length < 2 ^ w ∧
        tankP + (sumInc + 1 + 4 * sumSq + (20 * sumInc + 5 + R)) < 2 ^ w⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      (gBuf ↦ g0) * (gBuf + 1 ↦ g1) * Assn.list (gBuf + 2) gEsBuf *
      Assn.tank tankP (sumInc + 1 + 4 * sumSq + (20 * sumInc + 5 + R))
  post := fun (L, S, A, vOut, bdOut, gEsBuf, R) args r =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (gBuf : ℕ) (tankP : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (vMark : List ℕ) (vLen : ℕ) (bdLen : ℕ)
      (rest : List ℕ) (R' : ℕ),
      let H := lsPrimalGraph S vMark A vLen
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP] ∧
        r = tankP + vLen + 1 + (H.m + H.m) + (H.m + H.m) ∧ R ≤ R' ∧
        rest.length + (H.m + H.m) = gEsBuf.length ∧
        LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list aPtr A * Assn.list vOutP vOut' *
      Assn.list bdOutP bdOut' * (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      Assn.list gBuf H.encode * Assn.list (gBuf + 2 + (H.m + H.m)) rest *
      Wram.incAssn tankP (tankP + vLen + 1) (tankP + vLen + 1 + (H.m + H.m)) H *
      Assn.list r (lsBdNums vMark bdOut' bdLen) *
      Assn.list (r + bdLen) (List.replicate bdLen 0) *
      Assn.list (r + bdLen + bdLen) (List.replicate vLen 0) *
      Assn.list (r + bdLen + bdLen + vLen) (List.replicate vLen 0) *
      Assn.list (r + bdLen + bdLen + vLen + vLen) (List.replicate vLen 0) *
      Assn.list (r + bdLen + bdLen + vLen + vLen + vLen) (List.replicate vLen 0) *
      Assn.list (r + bdLen + bdLen + vLen + vLen + vLen + vLen)
        (List.replicate (Flow.flowSpace vLen) 0) *
      Assn.tank (r + bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen) R'

theorem lsPrep_meets {w : ℕ} {p : Program} {f primalP bdIdxP : ℕ}
    (hp : p.procs[f]? = some (lsPrep primalP bdIdxP))
    (hprim : Meets w p primalP ((lsPrimalSpec w).withCost fun x _ =>
      350 * lsCliqWork x.2.1.toHGraph x.2.2.1 + 800))
    (hbdi : Meets w p bdIdxP ((lsBdIdxSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 30)) :
    Meets w p f ((lsPrepSpec w).withCost fun x _ =>
      350 * lsCliqWork x.2.1.toHGraph x.2.2.1 + 40 * lsSumInc x.2.1.toHGraph x.2.2.1 + 900) := by
  sep_enter ⟨L, S, A, vOut, bdOut, gEsBuf, R⟩ with hV hndA hAsub hcapVOut hcapBOut hcapG hfitA
    hdesc hvD hvM heH hiV heiN haP hvOutP hbdOutP hhdrP hgP htankP
  have hvI := card_edgeVerts_le_sumInc S.toHGraph hndA
  unfold lsSumInc lsSumSq at *
  sep_step from (L, S, A, vOut, bdOut, gEsBuf,
    20 * (A.map fun e => (S.toHGraph.inc e).card).sum + 5 + R)
  have hout : LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen := by assumption
  have hrem : 20 * (A.map fun e => (S.toHGraph.inc e).card).sum + 5 + R ≤ rem' := by assumption
  have hh2 : h2 = tankP + (lsPrimalGraph S vMark A vLen).n + 1 +
      ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
      ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) := by assumption
  rw [← hh2]
  simp only [lsPrimalGraph_n] at hh2 ⊢
  have hbd : bdLen ≤ vLen := hout.bdLen_eq ▸ hout.vLen_eq ▸ lam_le_card_edgeVerts _ _
  have hvL : vLen ≤ (A.map fun e => (S.toHGraph.inc e).card).sum := hout.vLen_eq ▸ hvI
  have hfsv : Flow.flowSpace vLen = 14 * vLen + 5 := rfl
  have hk : rem' = (bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen) +
      (rem' - (bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen)) := by wr_omega
  have hbdlt : ∀ v ∈ bdOut'.take bdLen, v < S.capV := fun v hv =>
    ls_lt_capV_of_mem_edgeVerts hV hAsub (ls_mem_edgeVerts_of_mem_bd
      (hout.bd_set ▸ List.mem_toFinset.mpr hv))
  have hbdle : bdLen ≤ bdOut'.length := hout.len_bdOut ▸ hout.bdLen_le
  have hlenM := hout.len_vMark
  sep_step
  sep_apply (congrArg (Assn.tank h2) hk)
  sep_apply (Assn.tank_take h2 (bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen)
    (rem' - (bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen)))
  sep_apply (ls_carve h2 bdLen vLen (Flow.flowSpace vLen))
  rw [show h2 + (bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen) =
    h2 + bdLen + bdLen + vLen + vLen + vLen + vLen + Flow.flowSpace vLen by wr_omega]
  sep_step from (L, S, vMark, bdOut', bdLen, List.replicate bdLen 0)
  sep_run

end MinorDecomp
