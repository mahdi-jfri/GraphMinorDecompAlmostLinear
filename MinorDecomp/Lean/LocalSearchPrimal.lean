module

public import MinorDecomp.Lean.LocalSearchPrimalMath
public import MinorDecomp.Lean.HGraphOps
import MinorDecomp.Wram.FastArithHook

/-!
# Building the primal graph of an edge set (Korhonen, Lemma 7.1, first step)

Korhonen's proof of Lemma 7.1 (`lem:algffwlpre`) first builds the graph
`G*` on `V(A)`, with an edge `uv` whenever some `e ∈ A` has `u, v ∈ V(e)`, in time
`O(|A| · rank(G)²)`. The program `lsPrimal` does this on the stored hypergraph:

1. `hgComputeBd` lists `V(A)` in `vOut` and `bd(A)` in `bdOut`;
2. `hgMarkCompact` sets `vMark[vOut[i]] = i + 1`, so vertex `v` of `V(A)` gets number
   `vMark[v] - 1`;
3. `lsEmitClique` writes the pairs of each `e ∈ A`;
4. `incBuild` turns the edge list into incidence arrays.

The marks stay set, so that the caller can number the vertices of `bd(A)`. The result is the
graph `lsPrimalGraph`, which is the primal graph of `A` (`HGraph.PrimalGraphOf`). The cost is
`O(lsCliqWork G A)`, where `lsCliqWork G A = ∑_{e ∈ A} (|V(e)| + 1)² + 1 ≤ (rank(G) + 1)² |A| + 1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The work measure of `lsPrimal`: `∑_{e ∈ A} (|V(e)| + 1)² + 1`. -/
def lsCliqWork (G : HGraph ℕ ℕ) (A : List ℕ) : ℕ :=
  (A.map fun e => lsSq ((G.inc e).card + 1)).sum + 1

lemma sum_map_add_one (f : ℕ → ℕ) (A : List ℕ) :
    (A.map fun e => f e + 1).sum = (A.map f).sum + A.length := by
  induction A with
  | nil => simp
  | cons e A ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; wr_omega

lemma sum_map_lsSq_add_one (f : ℕ → ℕ) (A : List ℕ) :
    (A.map fun e => lsSq (f e + 1)).sum =
      (A.map fun e => lsSq (f e)).sum + 2 * (A.map f).sum + A.length := by
  induction A with
  | nil => simp
  | cons e A ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, lsSq_succ]; ring

/-- `lsCliqWork G A ≤ (r + 1)² |A| + 1` when every hyperedge of `A` has at most `r` vertices. -/
lemma lsCliqWork_le_rank (G : HGraph ℕ ℕ) (A : List ℕ) {r : ℕ}
    (hr : ∀ e ∈ A, (G.inc e).card ≤ r) :
    lsCliqWork G A ≤ (r + 1) * (r + 1) * A.length + 1 := by
  unfold lsCliqWork
  have : (A.map fun e => lsSq ((G.inc e).card + 1)).sum ≤ (r + 1) * (r + 1) * A.length := by
    induction A with
    | nil => simp
    | cons e A ih =>
      have h1 := hr e List.mem_cons_self
      have h2 := ih fun x hx => hr x (List.mem_cons_of_mem e hx)
      have h3 : lsSq ((G.inc e).card + 1) ≤ (r + 1) * (r + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      have h4 : (r + 1) * (r + 1) * (A.length + 1) = (r + 1) * (r + 1) * A.length + (r + 1) * (r + 1) := by
        ring
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      wr_omega
  wr_omega

/-- Build the primal graph of the hyperedges `aPtr[0..aLen)`. Writes `|V(A)|, λ(A)` at `outHdr`,
the graph at `gBuf` and its incidence arrays at `tankP`. Returns the next free tank address. -/
wram_def lsPrimal (computeBdP markCompactP cliqueP incBuildP : ℕ)
    (descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP) {
  bdLen := computeBdP(descP, aPtr, aLen, vOut, bdOut, outHdr)
  vLen := mem[outHdr]
  x := markCompactP(descP, vOut, vLen)
  m := 0
  i := 0
  while i < aLen {
    e := mem[aPtr + i]
    m := cliqueP(descP, e, gBuf + 2, m)
    i := i + 1
  }
  mem[gBuf] := vLen
  mem[gBuf + 1] := m
  h2 := incBuildP(gBuf, tankP)
  return h2
}

/-- The facts that `lsPrimal` returns about `V(A)`, `bd(A)` and the marks. -/
structure LsPrimalOut (S : HGState) (A vOut vOut' bdOut bdOut' vMark : List ℕ)
    (vLen bdLen : ℕ) : Prop where
  len_vOut : vOut'.length = vOut.length
  len_bdOut : bdOut'.length = bdOut.length
  vLen_le : vLen ≤ vOut.length
  bdLen_le : bdLen ≤ bdOut.length
  v_nodup : (vOut'.take vLen).Nodup
  v_set : (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts A.toFinset
  bd_nodup : (bdOut'.take bdLen).Nodup
  bd_set : (bdOut'.take bdLen).toFinset = S.toHGraph.bd A.toFinset
  vLen_eq : vLen = (S.toHGraph.edgeVerts A.toFinset).card
  bdLen_eq : bdLen = S.toHGraph.lam A.toFinset
  len_vMark : vMark.length = S.capV
  mark_at : ∀ i < vLen, vMark.getD (vOut'.getD i 0) 0 = i + 1
  mark_out : ∀ v < S.capV, v ∉ vOut'.take vLen → vMark.getD v 0 = 0
  primal : HGraph.PrimalGraphOf S.toHGraph A.toFinset (lsPrimalGraph S vMark A vLen)
    (fun i => vOut'.getD i 0) (fun v => vMark.getD v 0 - 1)
  m_le : (lsPrimalGraph S vMark A vLen).m ≤ (A.map fun e => lsSq (S.toHGraph.inc e).card).sum

def lsPrimalSpec (w : ℕ) :
    Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, A, vOut, bdOut, gEsBuf, remTank) args =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ)
      (gBuf : ℕ) (g0 : ℕ) (g1 : ℕ) (tankP : ℕ),
      let sumInc := (A.map fun e => (S.toHGraph.inc e).card).sum
      let sumSq := (A.map fun e => lsSq (S.toHGraph.inc e).card).sum
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP] ∧
        S.Valid ∧ A.Nodup ∧ (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧
        sumInc ≤ vOut.length ∧ sumInc ≤ bdOut.length ∧ 2 * sumSq ≤ gEsBuf.length ∧
        A.length + sumInc + 2 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        aPtr + A.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w ∧
        gBuf + 2 + gEsBuf.length < 2 ^ w ∧
        tankP + (sumInc + 1 + 4 * sumSq) < 2 ^ w⌝ *
      hgAssn L S * Assn.list aPtr A * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1) *
      (gBuf ↦ g0) * (gBuf + 1 ↦ g1) * Assn.list (gBuf + 2) gEsBuf *
      Assn.tank tankP (sumInc + 1 + 4 * sumSq + remTank)
  post := fun (L, S, A, vOut, bdOut, gEsBuf, remTank) args r =>
    ⨆ (aPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (gBuf : ℕ) (tankP : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (vMark : List ℕ) (vLen : ℕ) (bdLen : ℕ)
      (rest : List ℕ) (rem' : ℕ),
      let H := lsPrimalGraph S vMark A vLen
      ⌜args = [L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP] ∧
        r = tankP + H.n + 1 + (H.m + H.m) + (H.m + H.m) ∧ remTank ≤ rem' ∧
        rest.length + (H.m + H.m) = gEsBuf.length ∧
        LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list aPtr A * Assn.list vOutP vOut' *
      Assn.list bdOutP bdOut' * (outHdr ↦ vLen) * (outHdr + 1 ↦ bdLen) *
      Assn.list gBuf H.encode * Assn.list (gBuf + 2 + (H.m + H.m)) rest *
      Wram.incAssn tankP (tankP + H.n + 1) (tankP + H.n + 1 + (H.m + H.m)) H *
      Assn.tank r rem'

private structure PrimalBuildInv (S : HGState) (A vMark : List ℕ) (bufLen i : ℕ)
    (es : List (ℕ × ℕ)) (buf : List ℕ) : Prop where
  hi : i ≤ A.length
  lenB : buf.length = bufLen
  es_eq : es = lsPrimalEdges S vMark (A.take i)
  pref : buf.take (es.length + es.length) = hgFlatPairs es

lemma sum_lsEmitCliqueCost (f : ℕ → ℕ) (A : List ℕ) :
    (A.map fun e => lsEmitCliqueCost (f e) + 30).sum =
      60 * (A.map fun e => lsSq (f e)).sum + 140 * (A.map f).sum + 100 * A.length := by
  induction A with
  | nil => simp
  | cons e A ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, lsEmitCliqueCost] at ih ⊢; wr_omega

theorem lsPrimal_meets {w : ℕ} {p : Program} {f computeBdP markCompactP cliqueP incBuildP : ℕ}
    (hp : p.procs[f]? = some (lsPrimal computeBdP markCompactP cliqueP incBuildP))
    (hbd : Meets w p computeBdP ((hgComputeBdSpec w).withCost fun x _ =>
      220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150))
    (hmc : Meets w p markCompactP ((hgMarkCompactSpec w).withCost fun x _ => 40 * x.2.2.2 + 40))
    (hcl : Meets w p cliqueP ((lsEmitCliqueSpec w).withCost fun x _ =>
      lsEmitCliqueCost (x.2.1.toHGraph.inc x.2.2.2.1).card))
    (hinc : Meets w p incBuildP ((MinorDecomp.Wram.incBuildSpec w).withCost fun x _ =>
      MinorDecomp.Wram.incBuildCost x.1.n x.1.m)) :
    Meets w p f ((lsPrimalSpec w).withCost fun x _ => 350 * lsCliqWork x.2.1.toHGraph x.2.2.1 + 800) := by
  sep_enter ⟨L, S, A, vOut, bdOut, gEsBuf, remTank⟩ with hV hndA hAsub hcapVOut hcapBOut hcapG hfitA hdesc
    hvD hvM heH hiV heiN haP hvOutP hbdOutP hhdrP hgP htankP
  wr_set sumInc := (A.map fun e => (S.toHGraph.inc e).card).sum
  wr_set sumSq := (A.map fun e => lsSq (S.toHGraph.inc e).card).sum
  have hsum_split : ∀ i ≤ A.length,
      ((A.take i).map fun e => lsSq (S.toHGraph.inc e).card).sum +
      ((A.drop i).map fun e => lsSq (S.toHGraph.inc e).card).sum = sumSq := fun i _ => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hVcard_le : (S.toHGraph.edgeVerts A.toFinset).card ≤ sumInc :=
    hgOps_edgeVerts_card_le_sum_inc S.toHGraph A
  sep_step from (L, S, A, vOut, bdOut)
  sep_step
  have hvLen_eq : vLen = (S.toHGraph.edgeVerts A.toFinset).card := by assumption
  have hvOut'_nd : (vOut'.take vLen).Nodup := by assumption
  have hvOut'_set : (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts A.toFinset := by assumption
  have hvOut'_ltV : ∀ v ∈ vOut'.take vLen, v < S.capV := fun v hv => by
    rw [← List.mem_toFinset, hvOut'_set] at hv
    obtain ⟨e, heA, hve⟩ := HGraph.mem_edgeVerts.mp hv
    obtain ⟨s, hs, rfl⟩ := ((lsEdge_facts hV (hAsub e (List.mem_toFinset.mp heA))).2.2.2 _).mp hve
    exact (lsEdge_facts hV (hAsub e (List.mem_toFinset.mp heA))).2.2.1 s hs
  have hvl_le : vLen ≤ vOut.length := by assumption
  have hlen_vOut' : vOut'.length = vOut.length := by assumption
  sep_step from (L, S, vOut', vLen)
  have hmark_at : ∀ i < vLen, vMark.getD (vOut'.getD i 0) 0 = i + 1 := by assumption
  have hmark_out : ∀ v < S.capV, v ∉ vOut'.take vLen → vMark.getD v 0 = 0 := by assumption
  have hlen_vMark : vMark.length = S.capV := by assumption
  have hmark_w : ∀ v < S.capV, vMark.getD v 0 < 2 ^ w := fun v hv => by
    by_cases hin : v ∈ vOut'.take vLen
    · rw [List.mem_iff_getElem] at hin
      obtain ⟨i, hi, rfl⟩ := hin
      have hi' : i < vLen := by simp at hi; wr_omega
      have := hmark_at i hi'
      rw [List.getD_eq_getElem vOut' 0 (by wr_omega)] at this
      simp only [List.getElem_take]
      wr_omega
    · rw [hmark_out v hv hin]; wr_omega
  sep_step; sep_step
  -- Registers: [descP, aPtr, aLen, vOut, bdOut, outHdr, gBuf, tankP, bdLen, vLen, x, m, i, e, h2]
  sep_while (fun (q : ℕ × List (ℕ × ℕ) × List ℕ × ℕ) =>
    (⟨[L.descP, aPtr, A.length, vOutP, bdOutP, outHdr, gBuf, tankP,
       bdLen, vLen, 0, q.2.1.length, q.1, q.2.2.2, 0],
      PrimalBuildInv S A vMark gEsBuf.length q.1 q.2.1 q.2.2.1,
      ((A.drop q.1).map fun e => lsEmitCliqueCost (S.toHGraph.inc e).card + 30).sum +
        MinorDecomp.Wram.incBuildCost vLen sumSq + 100,
      [hgAssn L { S with vMark := vMark }, Assn.list aPtr A, Assn.list vOutP vOut',
        Assn.list bdOutP bdOut', (outHdr ↦ vLen), (outHdr + 1 ↦ bdLen),
        (gBuf ↦ g0), (gBuf + 1 ↦ g1), Assn.list (gBuf + 2) q.2.2.1,
        Assn.tank tankP (sumInc + 1 + 4 * sumSq + remTank)]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, [], gEsBuf, 0)
    with ⟨i, es, buf, e_r⟩
  · wr_set e₀ := A[i]'hcond
    have he₀ : e₀ ∈ S.toHGraph.edges := hAsub e₀ (List.getElem_mem hcond)
    have hdrop_eq : A.drop i = e₀ :: A.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have htake_eq : A.take (i + 1) = A.take i ++ [e₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
    have hs_part := hsum_split i (le_of_lt hcond)
    rw [hdrop_eq, List.map_cons, List.sum_cons] at hs_part
    have hlen_b := hinv.lenB
    have hlenE : es.length ≤ ((A.take i).map fun e => lsSq (S.toHGraph.inc e).card).sum := by
      rw [hinv.es_eq]
      exact length_lsPrimalEdges_le hV fun e he => hAsub e (List.mem_of_mem_take he)
    have hpref := hinv.pref
    have hcost_drop : ((A.drop i).map fun e => lsEmitCliqueCost (S.toHGraph.inc e).card + 30).sum =
        lsEmitCliqueCost (S.toHGraph.inc e₀).card + 30 +
          ((A.drop (i + 1)).map fun e => lsEmitCliqueCost (S.toHGraph.inc e).card + 30).sum := by
      rw [hdrop_eq, List.map_cons, List.sum_cons]
    sep_step
    sep_step from (L, S, vMark, e₀, es, buf)
    sep_step
    wr_set newEs := es ++ clqPairs (lsSlotIdx S.incV vMark) (S.eSlots e₀)
    sep_exists (i + 1, newEs, buf', e₀)
    refine ⟨by wr_omega, by rw [‹buf'.length = buf.length›]; exact hlen_b, ?_, by assumption⟩
    simp only [newEs]
    rw [htake_eq, hinv.es_eq]
    simp [lsPrimalEdges, List.flatMap_append]
  · have hieq : i = A.length := by have := hinv.hi; wr_omega
    subst i
    have hes : es = lsPrimalEdges S vMark A := by rw [hinv.es_eq, List.take_length]
    have hpref := hinv.pref
    have hlenB := hinv.lenB
    subst hes
    have hm_le : (lsPrimalGraph S vMark A vLen).m ≤ sumSq := length_lsPrimalEdges_le hV hAsub
    have hmH : (lsPrimalEdges S vMark A).length = (lsPrimalGraph S vMark A vLen).m := rfl
    have hP := primalGraphOf_lsPrimalGraph hV hAsub hvOut'_set (by wr_omega) hmark_at
    have hHvalid : (lsPrimalGraph S vMark A vLen).IsValid := hP.valid
    rw [hmH] at hpref ⊢
    sep_step; sep_step
    have hsplit_buf : buf = hgFlatPairs (lsPrimalEdges S vMark A) ++
        buf.drop ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) := by
      rw [← hpref, List.take_append_drop]
    have hG_enc : (gBuf ↦ vLen) * (gBuf + 1 ↦ (lsPrimalGraph S vMark A vLen).m) *
        Assn.list (gBuf + 2) (hgFlatPairs (lsPrimalEdges S vMark A)) =
        Assn.list gBuf (lsPrimalGraph S vMark A vLen).encode := by
      have hflat_eq : hgFlatPairs (lsPrimalEdges S vMark A) =
          (lsPrimalGraph S vMark A vLen).edges.flatMap (fun e => [e.1, e.2]) := rfl
      rw [hflat_eq]
      unfold Graph.encode encPairs
      simp only [Graph.m, Assn.list_cons]
      have h2 : gBuf + 1 + 1 = gBuf + 2 := by wr_omega
      rw [h2, mul_assoc]; rfl
    have hbuf_split_assn : Assn.list (gBuf + 2) buf =
        Assn.list (gBuf + 2) (hgFlatPairs (lsPrimalEdges S vMark A)) *
        Assn.list (gBuf + 2 + ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m))
          (buf.drop ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)) := by
      conv_lhs => rw [hsplit_buf]
      rw [Assn.list_append, length_hgFlatPairs, hmH]
    sep_apply hbuf_split_assn
    sep_apply hG_enc
    have hnH : (lsPrimalGraph S vMark A vLen).n = vLen := rfl
    have htank_split : sumInc + 1 + 4 * sumSq + remTank =
        ((lsPrimalGraph S vMark A vLen).n + 1 +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)) +
        (sumInc + 1 + 4 * sumSq - (vLen + 1 +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)) + remTank) := by
      rw [hnH]; wr_omega
    rw [htank_split]
    sep_step from (lsPrimalGraph S vMark A vLen, sumInc + 1 + 4 * sumSq - (vLen + 1 +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)) + remTank)
    have hcost_mono : MinorDecomp.Wram.incBuildCost (lsPrimalGraph S vMark A vLen).n
        (lsPrimalGraph S vMark A vLen).m ≤ MinorDecomp.Wram.incBuildCost vLen sumSq := by
      rw [hnH]; dsimp only [MinorDecomp.Wram.incBuildCost]; wr_omega
    have hout : LsPrimalOut S A vOut vOut' bdOut bdOut' vMark vLen bdLen :=
      ⟨hlen_vOut', by assumption, hvl_le, by rwa [hbdLen], hvOut'_nd, hvOut'_set,
        by rwa [hbdLen], by rwa [hbdLen], hvLen_eq, hbdLen, hlen_vMark,
        hmark_at, hmark_out, hP, hm_le⟩
    have hrest : (buf.drop ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)).length +
        ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) = gEsBuf.length := by
      have : (lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m ≤ buf.length := by
        have := congrArg List.length hsplit_buf
        rw [List.length_append, length_hgFlatPairs, hmH] at this
        wr_omega
      simp only [List.length_drop]; wr_omega
    rw [show tankP + ((lsPrimalGraph S vMark A vLen).n + 1 +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m)) =
        tankP + (lsPrimalGraph S vMark A vLen).n + 1 +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) +
          ((lsPrimalGraph S vMark A vLen).m + (lsPrimalGraph S vMark A vLen).m) by wr_omega]
    sep_run
  · have hsum_le := hgOps_sum_inc_le_edgeSetWork S.toHGraph A
    have hsq := sum_map_lsSq_add_one (fun e => (S.toHGraph.inc e).card) A
    have hcc : ((A.map fun e => lsEmitCliqueCost (S.toHGraph.inc e).card + 30).sum) =
        60 * sumSq + 140 * sumInc + 100 * A.length := by
      exact sum_lsEmitCliqueCost _ A
    simp only [lsCliqWork, edgeSetWork, List.drop_zero, MinorDecomp.Wram.incBuildCost] at hsum_le hcc ⊢
    have hlen := sum_map_add_one (fun e => (S.toHGraph.inc e).card) A
    wr_omega
  · refine ⟨Nat.zero_le _, rfl, by simp [lsPrimalEdges], by simp [hgFlatPairs]⟩

end MinorDecomp
