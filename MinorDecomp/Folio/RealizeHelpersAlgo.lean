module

public import MinorDecomp.Folio.RowModelAlgo
public import MinorDecomp.Folio.GenericFolioTables
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Operation 1: Bounded Realizing Graph (Section 14)

This file implements and verifies the deterministic Word-RAM procedures for Operation 1 of
Lemma 14.1:
1. `specToConcreteRowProg`: converts one `RowSpec.encodeFlat` entry from `rowTable a d` into
   `spec.toConcreteRow.encode` in a reusable scratch buffer, returning the end pointer of
   `spec.encodeFlat`.
2. `fillGraphFromBitsProg`: builds `flatAdjMat (graphOfBits n bits)` from `(allPairs n, bits)`.
3. `emitGraphFromBitsProg`: emits `(graphOfBits n bits).encode` at `outPtr`.
4. `checkGraphMatchesProg`: checks named adjacencies (when `checkAdj = 1`) and `matchesFolio a d vec`.
5. `findRealizingGraphProg`: searches `n = a, a + 1, …` and `bits ∈ allLists 2 (allPairs n).length`
   and emits the first matching simple realizing graph `H` (serving both general-`d` recursion with
   `checkAdj = 0` and `d = 0` `rootedGraphSpec` with `checkAdj = 1`, without evaluating `f_613` at
   run time).
6. `realizeMod`: deterministic `Module String` bundling these procedures.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers for `specToConcreteRow` and `graphOfBits` -/

/-- Upper bound on `(spec.toConcreteRow).encode.length` for any `spec : RowSpec a d`. -/
def maxRowBufLen (a d : ℕ) : ℕ :=
  let K := a + d
  2 + 2 * (K * K) + 1 + 2 * K + a

theorem rowSpec_rEdges_len_le {a d : ℕ} (spec : RowSpec a d) :
    spec.rEdges.length ≤ (a + d) * (a + d) := by
  have hsub : spec.rEdges.toFinset ⊆ (Finset.range (a + d)) ×ˢ (Finset.range (a + d)) := by
    intro e he
    have hmem : e ∈ spec.rEdges := List.mem_toFinset.mp he
    have hlt := spec.rEdges_lt e hmem
    have hrN := spec.rN_le
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by wr_omega), Finset.mem_range.mpr (by wr_omega)⟩
  rw [← List.toFinset_card_of_nodup spec.rEdges_nd]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem graph_encode_len_r (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hf : ∀ (es : List (ℕ × ℕ)), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with | nil => simp | cons _ t ih => simp [ih]; wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * G.edges.length
  simp only [List.length_cons, hf]; wr_omega

theorem rowSpec_toConcreteRow_enc_len_le {a d : ℕ} (spec : RowSpec a d) :
    spec.toConcreteRow.encode.length ≤ maxRowBufLen a d := by
  have hrN := spec.rN_le
  have hrM := rowSpec_rEdges_len_le spec
  have hvalid := spec.toConcreteRow_isValid
  have hgn : spec.toConcreteRow.graph.n = spec.rN := rfl
  have hlen : spec.toConcreteRow.labels.length = spec.rN := by rw [hvalid.2.1, hgn]
  have hsum_lbl : (spec.toConcreteRow.labels.flatMap encList).length ≤ spec.rN + a := by
    have hcard : ∀ u ≤ spec.rN, ((spec.toConcreteRow.labels.take u).flatMap encList).length =
        u + ((spec.toConcreteRow.labels.take u).flatMap id).length := by
      intro u; induction u with
      | zero => intro _; simp
      | succ u ih =>
        intro hu
        have hult : u < spec.toConcreteRow.labels.length := by wr_omega
        rw [List.take_succ_eq_append_getElem hult, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih (by wr_omega), encList, List.length_cons, id]
        wr_omega
    have hfull := hcard spec.rN le_rfl
    rw [← hlen, List.take_length] at hfull
    have hflat_nd : (spec.toConcreteRow.labels.flatMap id).Nodup := by
      have hgo : ∀ k ≤ spec.rN, ((spec.toConcreteRow.labels.take k).flatMap id).Nodup := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hklt : k < spec.toConcreteRow.labels.length := by wr_omega
          rw [List.take_succ_eq_append_getElem hklt, List.flatMap_append, List.flatMap_singleton,
            List.nodup_append]
          refine ⟨ih (by wr_omega), ?_, ?_⟩
          · rw [← List.getD_eq_getElem _ [] hklt]; exact (hvalid.2.2.1 k (by rw [hgn]; wr_omega)).1
          · intro x hx1 y hy2 hxy; subst hxy
            simp only [List.mem_flatMap, id] at hx1
            obtain ⟨l, hl, hxl⟩ := hx1
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
            have hj_lt : j < k := by simp only [List.length_take] at hj; wr_omega
            rw [List.getElem_take] at hxl
            rw [← List.getD_eq_getElem _ [] (by wr_omega)] at hxl
            rw [← List.getD_eq_getElem _ [] hklt] at hy2
            exact Finset.disjoint_left.mp (hvalid.2.2.2 j (by rw [hgn]; wr_omega) k (by rw [hgn]; wr_omega) (by wr_omega))
              (List.mem_toFinset.mpr hxl) (List.mem_toFinset.mpr hy2)
      have := hgo spec.rN le_rfl; rwa [← hlen, List.take_length] at this
    have hflat_sub : (spec.toConcreteRow.labels.flatMap id).toFinset ⊆ Finset.range a := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_flatMap, id] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
      rw [← List.getD_eq_getElem _ [] hu] at hxl
      exact Finset.mem_range.mpr ((hvalid.2.2.1 u (by rw [hgn]; wr_omega)).2 x hxl)
    have hflat_le : (spec.toConcreteRow.labels.flatMap id).length ≤ a := by
      rw [← List.toFinset_card_of_nodup hflat_nd]
      exact (Finset.card_le_card hflat_sub).trans (by simp)
    wr_omega
  have hge : spec.toConcreteRow.graph.encode.length = 2 + 2 * spec.rEdges.length :=
    graph_encode_len_r spec.toConcreteRow.graph
  have hle : (encLists spec.toConcreteRow.labels).length = 1 + (spec.toConcreteRow.labels.flatMap encList).length := by
    simp [encLists]; wr_omega
  unfold ConcreteRow.encode maxRowBufLen
  dsimp only
  rw [List.length_append, hge, hle]
  wr_omega

/-- Prefix graph built from the first `k` pairs of `allPairs n` selected by `bits`. -/
def graphOfBitsPrefix (n : ℕ) (bits : List ℕ) (k : ℕ) : Graph where
  n := n
  edges := ((allPairs n).take k).zipIdx.filterMap fun ⟨e, idx⟩ =>
    if bits.getD idx 0 == 1 then some e else none

theorem graphOfBitsPrefix_zero (n : ℕ) (bits : List ℕ) :
    graphOfBitsPrefix n bits 0 = ⟨n, []⟩ := by
  simp [graphOfBitsPrefix]

private lemma zipIdx_filterMap_eq_selectByBits {α : Type*} : ∀ (l : List α) (bits : List ℕ),
    (l.zipIdx.filterMap fun ⟨e, idx⟩ => if bits.getD idx 0 == 1 then some e else none) =
      selectByBits l bits := by
  intro l; induction l with
  | nil => intro _; simp [selectByBits]
  | cons a t ih =>
    intro bits
    have hzip : (a :: t).zipIdx = (a, 0) :: t.zipIdx.map (fun p => (p.1, p.2 + 1)) := by
      rw [List.zipIdx_cons, List.zipIdx_eq_map_add]
      congr 1; apply List.map_congr_left; intro ⟨x, j⟩ _; simp [Nat.add_comm]
    rw [hzip, List.filterMap_cons, List.filterMap_map]
    cases bits with
    | nil =>
      simp only [List.getD_nil, beq_iff_eq, show (0 : ℕ) ≠ 1 by wr_omega, ↓reduceIte, selectByBits]
      rw [List.filterMap_eq_nil_iff]; intro p _; simp
    | cons b bs =>
      have htl : (t.zipIdx.filterMap ((fun x : α × ℕ => if (b :: bs).getD x.2 0 == 1 then some x.1 else none) ∘
          fun p => (p.1, p.2 + 1))) = selectByBits t bs := by
        have := ih bs
        convert this using 2
        rename_i x _; cases x; rfl
      simp only [List.getD_cons_zero, selectByBits]
      by_cases hb : b = 1
      · subst hb; simp only [beq_self_eq_true, ↓reduceIte, htl]
      · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte, htl]

theorem graphOfBitsPrefix_full (n : ℕ) (bits : List ℕ) :
    graphOfBitsPrefix n bits (allPairs n).length = graphOfBits n bits := by
  unfold graphOfBitsPrefix graphOfBits
  rw [List.take_length, zipIdx_filterMap_eq_selectByBits]

theorem graphOfBitsPrefix_succ (n : ℕ) (bits : List ℕ) {k : ℕ} (hk : k < (allPairs n).length) :
    (graphOfBitsPrefix n bits (k + 1)).edges =
      (graphOfBitsPrefix n bits k).edges ++
        if bits.getD k 0 == 1 then [(allPairs n)[k]'hk] else [] := by
  unfold graphOfBitsPrefix
  simp only [List.take_succ_eq_append_getElem hk]
  have hzip : ((allPairs n).take k ++ [(allPairs n)[k]'hk]).zipIdx =
      ((allPairs n).take k).zipIdx ++ [((allPairs n)[k]'hk, k)] := by
    rw [List.zipIdx_append, List.length_take, Nat.min_eq_left (by wr_omega)]
    simp [List.zipIdx]
  rw [hzip, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases bits.getD k 0 == 1 <;> simp

theorem flatAdjMat_graphOfBitsPrefix_zero (n : ℕ) (bits : List ℕ) :
    flatAdjMat (graphOfBitsPrefix n bits 0) = List.replicate (n * n) 0 := by
  rw [graphOfBitsPrefix_zero]; exact flatAdjMatPrefix_zero ⟨n, []⟩

theorem allPairs_mem_lt {n : ℕ} {e : ℕ × ℕ} (he : e ∈ allPairs n) : e.1 < e.2 ∧ e.2 < n := by
  have he' : e ∈ ((List.range n).map fun u => (List.range n).filterMap fun v =>
      if u < v then some (u, v) else none).flatten := he
  rw [List.mem_flatten] at he'
  rcases he' with ⟨l, hl, hel⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨u, _, rfl⟩
  rw [List.mem_filterMap] at hel
  rcases hel with ⟨v, hv, hif⟩
  rw [List.mem_range] at hv
  split_ifs at hif with huv
  simp only [Option.some.injEq] at hif; rw [← hif]; exact ⟨huv, hv⟩

theorem flatAdjMat_graphOfBitsPrefix_succ (n : ℕ) (bits : List ℕ) {k : ℕ}
    (hk : k < (allPairs n).length) :
    let e := (allPairs n)[k]'hk
    flatAdjMat (graphOfBitsPrefix n bits (k + 1)) =
      if bits.getD k 0 == 1 then
        ((flatAdjMat (graphOfBitsPrefix n bits k)).set (e.1 * n + e.2) 1).set (e.2 * n + e.1) 1
      else flatAdjMat (graphOfBitsPrefix n bits k) := by
  intro e
  have he_lt : e.1 < e.2 ∧ e.2 < n := allPairs_mem_lt (List.getElem_mem hk)
  have hstep := graphOfBitsPrefix_succ n bits hk
  by_cases hb : (bits.getD k 0 == 1) = true
  · simp only [hb, ↓reduceIte] at hstep ⊢
    wr_set G1 : Graph := ⟨n, (graphOfBitsPrefix n bits k).edges ++ [e]⟩
    have hG1n : G1.n = n := rfl
    have hEq1 : graphOfBitsPrefix n bits (k + 1) = G1 := by
      unfold graphOfBitsPrefix at hstep ⊢; dsimp only [G1]; congr 1
    rw [hEq1]
    have hm1 : (graphOfBitsPrefix n bits k).edges.length < G1.m := by simp [G1, Graph.m]
    have hm1' : (graphOfBitsPrefix n bits k).edges.length < ((graphOfBitsPrefix n bits k).edges ++ [e]).length := hm1
    have he_eq : G1.edges[(graphOfBitsPrefix n bits k).edges.length]'hm1 = e := by
      change ((graphOfBitsPrefix n bits k).edges ++ [e])[(graphOfBitsPrefix n bits k).edges.length]'hm1' = e
      rw [List.getElem_append_right le_rfl]; simp
    have hsucc := flatAdjMatPrefix_succ G1 hm1 (by rw [he_eq, hG1n]; wr_omega) (by rw [he_eq, hG1n]; wr_omega)
    have hfull : flatAdjMatPrefix G1 ((graphOfBitsPrefix n bits k).edges.length + 1) = flatAdjMat G1 := by
      have : (graphOfBitsPrefix n bits k).edges.length + 1 = G1.m := by simp [G1, Graph.m]
      rw [this, flatAdjMatPrefix_full]
    have hprev : flatAdjMatPrefix G1 (graphOfBitsPrefix n bits k).edges.length =
        flatAdjMat (graphOfBitsPrefix n bits k) := by
      unfold flatAdjMatPrefix
      change flatAdjMat ⟨n, ((graphOfBitsPrefix n bits k).edges ++ [e]).take (graphOfBitsPrefix n bits k).edges.length⟩ = _
      rw [List.take_left]; rfl
    rw [← hfull, hsucc, he_eq, hprev, hG1n, ite_eq_right (fun h => by wr_omega)]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have hEq : graphOfBitsPrefix n bits (k + 1) = graphOfBitsPrefix n bits k := by
      show Graph.mk n (graphOfBitsPrefix n bits (k + 1)).edges = Graph.mk n (graphOfBitsPrefix n bits k).edges
      rw [hstep, List.append_nil]
    rw [hEq]

/-! ## Section 2: `specToConcreteRowProg`, `fillGraphFromBitsProg`, `emitGraphFromBitsProg` -/

/-- Converts `spec.encodeFlat` at `srcPtr` into `spec.toConcreteRow.encode` at `dstPtr`,
returning `srcPtr + spec.encodeFlat.length`. -/
wram_def specToConcreteRowProg (copyP : ℕ) (a, srcPtr, dstPtr) {
  rN := mem[srcPtr]
  p := srcPtr + 1
  u := 0
  while u < rN {
    len := mem[p]
    p := p + 1 + len
    u := u + 1
  }
  rM := mem[p]
  mem[dstPtr] := rN
  mem[dstPtr + 1] := rM
  x := copyP(p + 1, dstPtr + 2, rM + rM)
  out := dstPtr + 2 + rM + rM
  mem[out] := rN
  out := out + 1
  q := srcPtr + 1
  u := 0
  while u < rN {
    len := mem[q]
    q := q + 1
    cntPos := out
    out := out + 1
    cnt := 0
    j := 0
    while j < len {
      v := mem[q]
      if v < a {
        mem[out] := v
        out := out + 1
        cnt := cnt + 1
      } else {
        skip
      }
      q := q + 1
      j := j + 1
    }
    mem[cntPos] := cnt
    u := u + 1
  }
  return p + 1 + rM + rM
}

/-- Clean sigma-typed spec for `specToConcreteRowProg`, parameterized by destination capacity `cap`. -/
def specToRowSpec (w : ℕ) : Spec ((Σ p : ℕ × ℕ, RowSpec p.1 p.2) × ℕ) where
  pre := fun (⟨⟨a, d⟩, spec⟩, cap) args => ⨆ (srcPtr : ℕ) (dstPtr : ℕ),
    ⌜args = [a, srcPtr, dstPtr] ∧
      spec.toConcreteRow.encode.length ≤ cap ∧
      srcPtr + spec.encodeFlat.length < 2 ^ w ∧
      dstPtr + cap < 2 ^ w ∧
      a + d + 2 < 2 ^ w ∧ spec.rEdges.length * 2 + 4 < 2 ^ w⌝ *
    Assn.list srcPtr spec.encodeFlat *
    Assn.block dstPtr cap
  post := fun (⟨⟨a, _d⟩, spec⟩, cap) args endSrc => ⨆ (srcPtr : ℕ) (dstPtr : ℕ),
    ⌜args = [a, srcPtr, dstPtr] ∧ endSrc = srcPtr + spec.encodeFlat.length⌝ *
    Assn.list srcPtr spec.encodeFlat *
    Assn.list dstPtr spec.toConcreteRow.encode *
    Assn.block (dstPtr + spec.toConcreteRow.encode.length) (cap - spec.toConcreteRow.encode.length)

def specToRowCost {a d : ℕ} (spec : RowSpec a d) : ℕ :=
  80 * spec.encodeFlat.length + 100 * spec.rN + 200

/-- Helper: prefix of `encLists (ls.map (List.filter (· < a)))` after `u` sublists plus `j` items
of sublist `u`. -/
private def filtPrefixWords (a : ℕ) (ls : List (List ℕ)) (u : ℕ) : List ℕ :=
  ls.length :: ((ls.take u).map (List.filter (· < a))).flatMap encList

private lemma filtPrefixWords_zero (a : ℕ) (ls : List (List ℕ)) :
    filtPrefixWords a ls 0 = [ls.length] := by simp [filtPrefixWords]

private lemma filtPrefixWords_full (a : ℕ) (ls : List (List ℕ)) :
    filtPrefixWords a ls ls.length = encLists (ls.map (List.filter (· < a))) := by
  simp [filtPrefixWords, encLists]

private lemma filtPrefixWords_succ (a : ℕ) (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    filtPrefixWords a ls (u + 1) =
      filtPrefixWords a ls u ++ ((ls[u]'hu).filter (· < a)).length :: ((ls[u]'hu).filter (· < a)) := by
  unfold filtPrefixWords
  rw [List.take_succ_eq_append_getElem hu, List.map_append, List.map_singleton,
    List.flatMap_append, List.flatMap_singleton, encList]
  simp [List.cons_append]

private lemma list_set_append_head {xs ys : List ℕ} {v x : ℕ} :
    (xs ++ x :: ys).set xs.length v = xs ++ v :: ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

set_option maxHeartbeats 1200000 in
theorem specToRow_meets {w : ℕ} {prog : Program} {f copyP : ℕ}
    (hp : prog.procs[f]? = some (specToConcreteRowProg copyP))
    (hcopy : Meets w prog copyP ((copySpec w).withCost fun x _ => 18 * x.1.length + 12)) :
    Meets w prog f ((specToRowSpec w).withCost fun x _ => specToRowCost x.1.2) := by
  sep_enter ⟨⟨⟨a, d⟩, spec⟩, cap⟩ with hcap hsrcW hdstW hadW hmW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrN_le : spec.rN ≤ a + d := spec.rN_le
  have hclen : spec.constituents.length = spec.rN := spec.constituents_len
  wr_set cEnc := encLists spec.constituents
  wr_set eFlat := spec.rEdges.flatMap fun e => [e.1, e.2]
  have heFlat_len : eFlat.length = 2 * spec.rEdges.length := by
    unfold eFlat; induction spec.rEdges with | nil => simp | cons _ t ih => simp [ih]; wr_omega
  have hsf_eq : spec.encodeFlat = cEnc ++ spec.rEdges.length :: eFlat := rfl
  have hsf_len : spec.encodeFlat.length = cEnc.length + 1 + 2 * spec.rEdges.length := by
    rw [hsf_eq, List.length_append, List.length_cons, heFlat_len]; wr_omega
  have hcr_eq : spec.toConcreteRow.encode =
      (spec.rN :: spec.rEdges.length :: eFlat) ++ encLists (spec.constituents.map (List.filter (· < a))) := rfl
  have hcEnc_pos : 1 ≤ cEnc.length := by simp [cEnc, encLists]
  -- first word of `cEnc` is the constituent count `spec.rN`
  have hcEnc0 : cEnc[0] = spec.rN := by simp [cEnc, encLists, hclen]
  sep_apply (congrArg (Assn.list srcPtr) hsf_eq)
  sep_apply (Assn.list_append (a := srcPtr) (l₁ := cEnc) (l₂ := spec.rEdges.length :: eFlat))
  refine se_unpack_block (pre := [Assn.list srcPtr cEnc, Assn.list (srcPtr + cEnc.length) (spec.rEdges.length :: eFlat)])
    (post := []) fun dst0 hdst0 => ?_
  sep_step -- rN := mem[srcPtr]
  sep_step -- p := srcPtr + 1
  sep_step -- u := 0
  -- Loop 1: skip `encLists spec.constituents`
  sep_while
    (fun (st : ℕ × ℕ) =>
      let u := st.1; let len_ := st.2
      ⟨[a, srcPtr, dstPtr, spec.rN, srcPtr + encListsPrefixLen spec.constituents u, u, len_,
        0, 0, 0, 0, 0, 0, 0, 0],
       u ≤ spec.rN,
       30 * (spec.rN - u) + (65 * spec.encodeFlat.length + 60 * spec.rN + 140),
       [Assn.list srcPtr cEnc, Assn.list (srcPtr + cEnc.length) (spec.rEdges.length :: eFlat),
        Assn.list dstPtr dst0]⟩)
    (fun st => spec.rN - st.1)
    from (0, 0)
    with ⟨u, len_⟩
  · have hu_lt : u < spec.rN := by wr_omega
    have hu_ll : u < spec.constituents.length := by wr_omega
    have hget_len := encLists_getElem_len spec.constituents hu_ll
    have hsucc := encListsPrefixLen_succ spec.constituents hu_ll
    have hpref_le : encListsPrefixLen spec.constituents (u + 1) ≤ cEnc.length := by
      rw [← encListsPrefixLen_full spec.constituents]
      unfold encListsPrefixLen
      have ht : spec.constituents = spec.constituents.take (u + 1) ++ spec.constituents.drop (u + 1) :=
        (List.take_append_drop (u + 1) spec.constituents).symm
      conv_rhs => rw [List.take_length, ht, List.flatMap_append, List.length_append]
      wr_omega
    sep_step -- len := mem[p]
    have hlen_eq : len = (spec.constituents.getD u []).length := by rw [hlen, hget_len]
    subst hlen_eq
    sep_step -- p := p + 1 + len
    sep_step -- u := u + 1
  · have hueq : u = spec.rN := by wr_omega
    subst hueq
    have hfull_c : encListsPrefixLen spec.constituents spec.rN = cEnc.length := by
      rw [← hclen, encListsPrefixLen_full]
    have hdst_ge : 2 + 2 * spec.rEdges.length + 1 ≤ dst0.length := by
      have : 2 + 2 * spec.rEdges.length + 1 ≤ spec.toConcreteRow.encode.length := by
        rw [hcr_eq]; simp [heFlat_len, encLists]; wr_omega
      wr_omega
    sep_apply (show Assn.list (srcPtr + cEnc.length) (spec.rEdges.length :: eFlat) =
        ((srcPtr + cEnc.length) ↦ spec.rEdges.length) * Assn.list (srcPtr + cEnc.length + 1) eFlat by
      simp [Assn.list])
    have hdst_sp : dst0 = (dst0.take 2) ++ ((dst0.drop 2).take (2 * spec.rEdges.length)) ++
        dst0.drop (2 + 2 * spec.rEdges.length) := by
      have h1 : dst0.take (2 + 2 * spec.rEdges.length) = dst0.take 2 ++ (dst0.drop 2).take (2 * spec.rEdges.length) := by
        rw [← List.take_append_drop 2 (dst0.take (2 + 2 * spec.rEdges.length)), List.take_take,
          Nat.min_eq_left (by wr_omega), List.drop_take]
        simp
      rw [← h1, List.take_append_drop]
    sep_apply (congrArg (Assn.list dstPtr) hdst_sp)
    sep_apply (Assn.list_append (a := dstPtr) (l₁ := dst0.take 2 ++ (dst0.drop 2).take (2 * spec.rEdges.length))
      (l₂ := dst0.drop (2 + 2 * spec.rEdges.length)))
    sep_apply (Assn.list_append (a := dstPtr) (l₁ := dst0.take 2) (l₂ := (dst0.drop 2).take (2 * spec.rEdges.length)))
    have ht2_len : (dst0.take 2).length = 2 := by simp; wr_omega
    have hed_len : ((dst0.drop 2).take (2 * spec.rEdges.length)).length = 2 * spec.rEdges.length := by simp; wr_omega
    wr_set dstTail := dst0.drop (2 + 2 * spec.rEdges.length)
    have hdstTail_len : dstTail.length = cap - (2 + 2 * spec.rEdges.length) := by simp [dstTail, hdst0]
    sep_step -- rM := mem[p]
    subst hrM
    sep_step -- mem[dstPtr] := rN
    sep_step -- mem[dstPtr + 1] := rM
    have hset2 : ((dst0.take 2).set 0 spec.rN).set 1 spec.rEdges.length = [spec.rN, spec.rEdges.length] := by
      cases h : dst0.take 2 with
      | nil => rw [h] at ht2_len; simp at ht2_len
      | cons a0 t0 =>
        cases t0 with
        | nil => rw [h] at ht2_len; simp at ht2_len
        | cons a1 t1 =>
          cases t1 with
          | nil => simp
          | cons _ _ => rw [h] at ht2_len; simp at ht2_len
    sep_apply (congrArg (Assn.list dstPtr) hset2)
    sep_step from (eFlat, (dst0.drop 2).take (2 * spec.rEdges.length)) -- copyP
    sep_step -- out := dstPtr + 2 + rM + rM
    have hgr_rejoin : Assn.list dstPtr [spec.rN, spec.rEdges.length] * Assn.list (dstPtr + 2) eFlat =
        Assn.list dstPtr (spec.rN :: spec.rEdges.length :: eFlat) := by
      rw [show (2 : ℕ) = [spec.rN, spec.rEdges.length].length from rfl, ← Assn.list_append]; rfl
    sep_apply (show Assn.list (dstPtr + (dst0.take 2).length) eFlat = Assn.list (dstPtr + 2) eFlat by rw [ht2_len])
    sep_apply hgr_rejoin
    sep_apply (show Assn.list (dstPtr + (dst0.take 2 ++ (dst0.drop 2).take (2 * spec.rEdges.length)).length) dstTail =
        Assn.list (dstPtr + (2 + 2 * spec.rEdges.length)) dstTail by
      rw [List.length_append, ht2_len, hed_len])
    sep_step -- mem[out] := rN
    sep_step -- out := out + 1
    sep_step -- q := srcPtr + 1
    sep_step -- u := 0
    have htail_pos : 1 ≤ dstTail.length := by
      have : 2 + 2 * spec.rEdges.length + 1 ≤ spec.toConcreteRow.encode.length := by
        rw [hcr_eq]; simp [heFlat_len, encLists]; wr_omega
      wr_omega
    have hfl0 : (filtPrefixWords a spec.constituents 0).length = 1 := by simp [filtPrefixWords]
    have hset_tail0 : dstTail.set 0 spec.rN = filtPrefixWords a spec.constituents 0 ++ dstTail.drop 1 := by
      rw [filtPrefixWords_zero, ← hclen]
      cases h : dstTail with
      | nil => rw [h] at htail_pos; simp at htail_pos
      | cons x xs => simp
    sep_apply (congrArg (Assn.list (dstPtr + (2 + 2 * spec.rEdges.length))) hset_tail0)
    -- Loop 2: emit filtered `encLists (spec.constituents.map (List.filter (· < a)))`
    sep_while
      (fun (st2 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
        let u := st2.1; let len2 := st2.2.1; let cp2 := st2.2.2.1; let cnt2 := st2.2.2.2.1
        let j2 := st2.2.2.2.2.1; let v2 := st2.2.2.2.2.2.1; let remL := st2.2.2.2.2.2.2
        let pfx := filtPrefixWords a spec.constituents u
        ⟨[a, srcPtr, dstPtr, spec.rN, srcPtr + cEnc.length, u, len2, spec.rEdges.length, 0,
          dstPtr + (2 + 2 * spec.rEdges.length) + pfx.length,
          srcPtr + encListsPrefixLen spec.constituents u, cp2, cnt2, j2, v2],
         u ≤ spec.rN ∧ pfx.length + remL.length = cap - (2 + 2 * spec.rEdges.length),
         55 * (cEnc.length - encListsPrefixLen spec.constituents u) + 50 * (spec.rN - u) + 35,
         [Assn.list srcPtr cEnc, ((srcPtr + cEnc.length) ↦ spec.rEdges.length),
          Assn.list (srcPtr + cEnc.length + 1) eFlat,
          Assn.list dstPtr (spec.rN :: spec.rEdges.length :: eFlat),
          Assn.list (dstPtr + (2 + 2 * spec.rEdges.length)) (pfx ++ remL)]⟩)
      (fun st2 => spec.rN - st2.1)
      from (0, len_, 0, 0, 0, 0, dstTail.drop 1)
      with ⟨u2, len2, cp2, cnt2, j2, v2, remL⟩
    · have hu_lt : u2 < spec.rN := by wr_omega
      have hu_ll : u2 < spec.constituents.length := by wr_omega
      have hget_len := encLists_getElem_len spec.constituents hu_ll
      have hsucc_c := encListsPrefixLen_succ spec.constituents hu_ll
      have hpref_le : encListsPrefixLen spec.constituents (u2 + 1) ≤ cEnc.length := by
        rw [← encListsPrefixLen_full spec.constituents]
        unfold encListsPrefixLen
        have ht : spec.constituents = spec.constituents.take (u2 + 1) ++ spec.constituents.drop (u2 + 1) :=
          (List.take_append_drop (u2 + 1) spec.constituents).symm
        conv_rhs => rw [List.take_length, ht, List.flatMap_append, List.length_append]
        wr_omega
      wr_set pfx := filtPrefixWords a spec.constituents u2
      wr_set curC := spec.constituents[u2]'hu_ll
      have hcur_eq : spec.constituents.getD u2 [] = curC := List.getD_eq_getElem _ _ hu_ll
      have hpfx_next_le : (filtPrefixWords a spec.constituents (u2 + 1)).length ≤ cap - (2 + 2 * spec.rEdges.length) := by
        have hsub_le : (filtPrefixWords a spec.constituents (u2 + 1)).length ≤
            (encLists (spec.constituents.map (List.filter (· < a)))).length := by
          rw [← filtPrefixWords_full a spec.constituents]
          unfold filtPrefixWords
          have ht : spec.constituents = spec.constituents.take (u2 + 1) ++ spec.constituents.drop (u2 + 1) :=
            (List.take_append_drop (u2 + 1) spec.constituents).symm
          conv_rhs => rw [List.take_length, ht, List.map_append, List.flatMap_append]
          simp only [List.length_cons, List.length_append]; wr_omega
        have hcr_len : spec.toConcreteRow.encode.length =
            (2 + 2 * spec.rEdges.length) + (encLists (spec.constituents.map (List.filter (· < a)))).length := by
          rw [hcr_eq, List.length_append]; simp [heFlat_len]; wr_omega
        wr_omega
      have hrem_ge : 1 + (curC.filter (· < a)).length ≤ remL.length := by
        rw [filtPrefixWords_succ a spec.constituents hu_ll] at hpfx_next_le
        simp only [List.length_append, List.length_cons] at hpfx_next_le
        dsimp only [pfx, curC] at hinv_1_1 ⊢; wr_omega
      cases hrem : remL with
      | nil => rw [hrem] at hrem_ge; simp at hrem_ge
      | cons cntSlot remTail =>
        sep_step -- len := mem[q]
        have hlen_eq : len = curC.length := by rw [hlen, hget_len, hcur_eq]
        subst hlen_eq
        sep_step -- q := q + 1
        sep_step -- cntPos := out
        sep_step -- out := out + 1
        sep_step -- cnt := 0
        sep_step -- j := 0
        sep_while
          (fun (st3 : ℕ × ℕ × List ℕ) =>
            let j := st3.1; let v3 := st3.2.1; let remJ := st3.2.2
            let fPref := (curC.take j).filter (· < a)
            ⟨[a, srcPtr, dstPtr, spec.rN, srcPtr + cEnc.length, u2, curC.length, spec.rEdges.length, 0,
              dstPtr + (2 + 2 * spec.rEdges.length) + pfx.length + 1 + fPref.length,
              srcPtr + encListsPrefixLen spec.constituents u2 + 1 + j,
              dstPtr + (2 + 2 * spec.rEdges.length) + pfx.length,
              fPref.length, j, v3],
             j ≤ curC.length ∧ fPref.length + remJ.length = remTail.length,
             50 * (curC.length - j) +
               55 * (cEnc.length - encListsPrefixLen spec.constituents (u2 + 1)) +
               50 * (spec.rN - (u2 + 1)) + 60,
             [Assn.list srcPtr cEnc, ((srcPtr + cEnc.length) ↦ spec.rEdges.length),
              Assn.list (srcPtr + cEnc.length + 1) eFlat,
              Assn.list dstPtr (spec.rN :: spec.rEdges.length :: eFlat),
              Assn.list (dstPtr + (2 + 2 * spec.rEdges.length)) (pfx ++ cntSlot :: (fPref ++ remJ))]⟩)
          (fun st3 => curC.length - st3.1)
          from (0, v2, remTail)
          with ⟨j, v3, remJ⟩
        · have hj_lt : j < curC.length := by wr_omega
          have hq_lt : encListsPrefixLen spec.constituents u2 + 1 + j < cEnc.length := by
            rw [hcur_eq] at hsucc_c; wr_omega
          have hget_v := encLists_getElem_entry spec.constituents hu_ll (by rwa [hcur_eq])
          have hget_v' : cEnc[encListsPrefixLen spec.constituents u2 + 1 + j]'(by wr_omega) = curC[j]'hj_lt := by
            refine Eq.trans hget_v ?_
            congr 1
          have htake_succ : (curC.take (j + 1)).filter (· < a) =
              (curC.take j).filter (· < a) ++ if curC[j]'hj_lt < a then [curC[j]'hj_lt] else [] := by
            rw [List.take_succ_eq_append_getElem hj_lt, List.filter_append, List.filter_cons, List.filter_nil]
            by_cases hlt : curC[j]'hj_lt < a <;> simp [hlt]
          sep_step -- v := mem[q]
          have hv_eq : v = curC[j]'hj_lt := by rw [hv]; convert hget_v' using 2; wr_omega
          subst hv_eq
          sep_step -- if v < a
          · have hv_lt : curC[j]'hj_lt < a := by wr_omega
            have hf_le : ((curC.take (j + 1)).filter (· < a)).length ≤ (curC.filter (· < a)).length := by
              have := List.take_append_drop (j + 1) curC
              conv_rhs => rw [← this, List.filter_append, List.length_append]
              wr_omega
            have hremJ_pos : 1 ≤ remJ.length := by
              rw [htake_succ, ite_eq_left_iff.mpr (fun h => absurd hv_lt h), List.length_append, List.length_singleton] at hf_le
              rw [hrem, List.length_cons] at hrem_ge
              wr_omega
            cases hrm : remJ with
            | nil => rw [hrm] at hremJ_pos; simp at hremJ_pos
            | cons slot remNext =>
              have hset_v : (pfx ++ cntSlot :: ((curC.take j).filter (· < a) ++ slot :: remNext)).set
                  (pfx.length + 1 + ((curC.take j).filter (· < a)).length) (curC[j]'hj_lt) =
                  pfx ++ cntSlot :: ((curC.take (j + 1)).filter (· < a) ++ remNext) := by
                have hre : pfx ++ cntSlot :: ((curC.take j).filter (· < a) ++ slot :: remNext) =
                    (pfx ++ cntSlot :: (curC.take j).filter (· < a)) ++ slot :: remNext := by
                  simp [List.append_assoc]
                rw [hre, show pfx.length + 1 + ((curC.take j).filter (· < a)).length =
                  (pfx ++ cntSlot :: (curC.take j).filter (· < a)).length by simp; wr_omega,
                  list_set_append_head, htake_succ, ite_eq_left_iff.mpr (fun h => absurd hv_lt h)]
                simp [List.append_assoc]
              have hout_lt_w : dstPtr + (2 + 2 * spec.rEdges.length) + pfx.length + 1 +
                  ((curC.take j).filter (· < a)).length + 1 < 2 ^ w := by
                rw [hrm, List.length_cons] at hinv_2_1; rw [hrem, List.length_cons] at hinv_1_1; wr_omega
              sep_step; sep_step -- mem[out] := v
              sep_apply (congrArg (Assn.list (dstPtr + (2 + 2 * spec.rEdges.length))) hset_v)
              sep_step; sep_step -- out := out + 1
              sep_step -- cnt := cnt + 1
              sep_step -- q := q + 1
              sep_step -- j := j + 1
              · rw [hout, htake_succ, ite_eq_left_iff.mpr (fun h => absurd hv_lt h), List.length_append, List.length_singleton]; wr_omega
              · rw [hcnt, htake_succ, ite_eq_left_iff.mpr (fun h => absurd hv_lt h), List.length_append, List.length_singleton]
              · rw [htake_succ, ite_eq_left_iff.mpr (fun h => absurd hv_lt h), List.length_append, List.length_singleton]
                rw [hrm, List.length_cons] at hinv_2_1; wr_omega
          · have hv_ge : ¬ curC[j]'hj_lt < a := by wr_omega
            have htake_eq : (curC.take (j + 1)).filter (· < a) = (curC.take j).filter (· < a) := by
              rw [htake_succ, ite_eq_right_iff.mpr (fun h => absurd h hv_ge), List.append_nil]
            sep_apply (show Assn.list (dstPtr + (2 + 2 * spec.rEdges.length))
                (pfx ++ cntSlot :: ((curC.take j).filter (· < a) ++ remJ)) =
                Assn.list (dstPtr + (2 + 2 * spec.rEdges.length))
                  (pfx ++ cntSlot :: ((curC.take (j + 1)).filter (· < a) ++ remJ)) by rw [htake_eq])
            sep_step -- skip
            sep_step -- q := q + 1
            sep_step -- j := j + 1
            all_goals (rw [htake_eq]; try exact hinv_2_1)
        · have hjeq : j = curC.length := by wr_omega
          subst hjeq
          have hcl : (curC.take curC.length).filter (· < a) = curC.filter (· < a) := by rw [List.take_length]
          have hset_cnt : (pfx ++ cntSlot :: ((curC.take curC.length).filter (· < a) ++ remJ)).set
              pfx.length ((curC.take curC.length).filter (· < a)).length =
              filtPrefixWords a spec.constituents (u2 + 1) ++ remJ := by
            rw [list_set_append_head, hcl, filtPrefixWords_succ a spec.constituents hu_ll]
            simp [pfx, curC, List.append_assoc]
          sep_step -- mem[cntPos] := cnt
          sep_apply (congrArg (Assn.list (dstPtr + (2 + 2 * spec.rEdges.length))) hset_cnt)
          sep_step -- u := u + 1
          all_goals (
            try rw [hcl] at hinv_2_1 ⊢
            try rw [filtPrefixWords_succ a spec.constituents hu_ll]
            try simp only [List.length_append, List.length_cons, List.take_length] at hinv_2_1 ⊢
            try rw [hrem, List.length_cons] at hinv_1_1
            try rw [hsucc_c, hcur_eq]
            dsimp only [pfx, curC] at hinv_1_1 hinv_2_1 ⊢
            wr_omega)
        · rw [hcur_eq] at hsucc_c; push_cast; wr_omega
    · have hu2eq : u2 = spec.rN := by wr_omega
      subst hu2eq
      have hfull_f : filtPrefixWords a spec.constituents spec.rN =
          encLists (spec.constituents.map (List.filter (· < a))) := by
        rw [← hclen, filtPrefixWords_full]
      have hsrc_rejoin : Assn.list srcPtr cEnc * ((srcPtr + cEnc.length) ↦ spec.rEdges.length) *
          Assn.list (srcPtr + cEnc.length + 1) eFlat = Assn.list srcPtr spec.encodeFlat := by
        rw [hsf_eq, Assn.list_append]
        have : Assn.list (srcPtr + cEnc.length) (spec.rEdges.length :: eFlat) =
            ((srcPtr + cEnc.length) ↦ spec.rEdges.length) * Assn.list (srcPtr + cEnc.length + 1) eFlat := by
          simp [Assn.list]
        rw [this]; ac_rfl
      sep_apply hsrc_rejoin
      sep_apply (show Assn.list dstPtr (spec.rN :: spec.rEdges.length :: eFlat) *
          Assn.list (dstPtr + (2 + 2 * spec.rEdges.length)) (filtPrefixWords a spec.constituents spec.rN ++ remL) ≤
          Assn.list dstPtr spec.toConcreteRow.encode *
          Assn.block (dstPtr + spec.toConcreteRow.encode.length) (cap - spec.toConcreteRow.encode.length) by
        rw [Assn.list_append, hfull_f]
        have h1 : Assn.list dstPtr (spec.rN :: spec.rEdges.length :: eFlat) *
            Assn.list (dstPtr + (2 + 2 * spec.rEdges.length)) (encLists (spec.constituents.map (List.filter (· < a)))) =
            Assn.list dstPtr spec.toConcreteRow.encode := by
          rw [hcr_eq, Assn.list_append]
          congr 2; simp [heFlat_len]; wr_omega
        have hlen_cr : spec.toConcreteRow.encode.length =
            (2 + 2 * spec.rEdges.length) + (encLists (spec.constituents.map (List.filter (· < a)))).length := by
          rw [hcr_eq, List.length_append]; simp [heFlat_len]; wr_omega
        rw [← mul_assoc, h1]
        refine Assn.mul_le_mul_of_le le_rfl ?_
        have hptr : dstPtr + (2 + 2 * spec.rEdges.length) +
            (encLists (spec.constituents.map (List.filter (· < a)))).length =
            dstPtr + spec.toConcreteRow.encode.length := by wr_omega
        rw [hptr]
        refine Assn.list_le_block ?_
        rw [hfull_f] at hinv_1_1; wr_omega)
      sep_step -- return p + 1 + rM + rM
  · unfold specToRowCost; push_cast; wr_omega

/-- Fills `hMat[0 .. n*n - 1]` with `flatAdjMat (graphOfBits n bits)` from `(pU, pV, bits)`. -/
wram_def fillGraphFromBitsProg (fillP : ℕ) (n, E, pU, pV, bits, hMat) {
  x := fillP(hMat, n * n, 0)
  k := 0
  while k < E {
    b := mem[bits + k]
    if b == 1 {
      u := mem[pU + k]
      v := mem[pV + k]
      mem[hMat + u * n + v] := 1
      mem[hMat + v * n + u] := 1
    } else {
      skip
    }
    k := k + 1
  }
  return 0
}

def fillGraphFromBitsSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (n, bits) args => ⨆ (pU : ℕ) (pV : ℕ) (bitsPtr : ℕ) (hMat : ℕ),
    let ps := allPairs n
    ⌜args = [n, ps.length, pU, pV, bitsPtr, hMat] ∧
      bits.length = ps.length ∧
      pU + ps.length < 2 ^ w ∧ pV + ps.length < 2 ^ w ∧
      bitsPtr + ps.length < 2 ^ w ∧ hMat + n * n < 2 ^ w ∧
      ps.length + 2 < 2 ^ w ∧ n + 2 < 2 ^ w⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.list bitsPtr bits *
    Assn.block hMat (n * n)
  post := fun (n, bits) args r => ⨆ (pU : ℕ) (pV : ℕ) (bitsPtr : ℕ) (hMat : ℕ),
    let ps := allPairs n
    ⌜args = [n, ps.length, pU, pV, bitsPtr, hMat] ∧ r = 0⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.list bitsPtr bits *
    Assn.list hMat (flatAdjMat (graphOfBits n bits))

def fillGraphFromBitsCost (n : ℕ) : ℕ :=
  20 * (n * n) + 80 * (allPairs n).length + 100

theorem fillGraphFromBits_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (fillGraphFromBitsProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((fillGraphFromBitsSpec w).withCost fun x _ => fillGraphFromBitsCost x.1) := by
  sep_enter ⟨n, bits⟩ with hblen hpUW hpVW hbitsW hmatW hEW hnW
  wr_set ps := allPairs n
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block (pre := [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
    Assn.list bitsPtr bits]) (post := []) fun mat0 hmat0 => ?_
  sep_step from (mat0, 0) -- fillP(hMat, n * n, 0)
  sep_apply (show Assn.list hMat (List.replicate mat0.length 0) =
      Assn.list hMat (flatAdjMat (graphOfBitsPrefix n bits 0)) by
    rw [hmat0, flatAdjMat_graphOfBitsPrefix_zero])
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let k := st.1; let b_ := st.2.1; let u_ := st.2.2.1; let v_ := st.2.2.2
      ⟨[n, ps.length, pU, pV, bitsPtr, hMat, 0, k, b_, u_, v_],
       k ≤ ps.length,
       70 * (ps.length - k) + 25,
       [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
        Assn.list bitsPtr bits, Assn.list hMat (flatAdjMat (graphOfBitsPrefix n bits k))]⟩)
    (fun st => ps.length - st.1)
    from (0, 0, 0, 0)
    with ⟨k, b_, u_, v_⟩
  · have hk_lt : k < ps.length := by wr_omega
    have he_lt : (ps[k]'hk_lt).1 < (ps[k]'hk_lt).2 ∧ (ps[k]'hk_lt).2 < n :=
      allPairs_mem_lt (List.getElem_mem hk_lt)
    have hidx1 : (ps[k]'hk_lt).1 * n + (ps[k]'hk_lt).2 < n * n := by wr_nlinarith
    have hidx2 : (ps[k]'hk_lt).2 * n + (ps[k]'hk_lt).1 < n * n := by wr_nlinarith
    have hmat_len : (flatAdjMat (graphOfBitsPrefix n bits k)).length = n * n := flatAdjMat_length _
    have hstep := flatAdjMat_graphOfBitsPrefix_succ n bits hk_lt
    sep_step -- b := mem[bits + k]
    sep_step -- if b == 1
    · have hb1 : (bits.getD k 0 == 1) = true := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [show bits[k]'(by wr_omega) = 1 by wr_omega]
      simp only [hb1, ↓reduceIte] at hstep
      sep_step; sep_step -- u := mem[pU + k]
      have hu_eq : u = (ps[k]'hk_lt).1 := by rw [hu, List.getElem_map]
      subst hu_eq
      sep_step; sep_step -- v := mem[pV + k]
      have hv_eq : v = (ps[k]'hk_lt).2 := by rw [hv, List.getElem_map]
      subst hv_eq
      sep_step; sep_step -- mem[hMat + u*n + v] := 1
      sep_step -- mem[hMat + v*n + u] := 1
      sep_apply (congrArg (Assn.list hMat) hstep.symm)
      sep_step -- k := k + 1
    · have hb0 : (bits.getD k 0 == 1) = false := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact beq_false_of_ne (by wr_omega)
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hstep
      sep_step -- skip
      sep_apply (congrArg (Assn.list hMat) hstep.symm)
      sep_step -- k := k + 1
  · have hkeq : k = ps.length := by wr_omega
    subst hkeq
    sep_apply (congrArg (Assn.list hMat) (congrArg flatAdjMat (graphOfBitsPrefix_full n bits)))
    sep_step -- return 0
  · unfold fillGraphFromBitsCost; rw [hmat0]; dsimp only [ps]; push_cast; wr_omega

/-- Emits `(graphOfBits n bits).encode` at `outPtr`, returning `outPtr + (graphOfBits n bits).encode.length`. -/
wram_def emitGraphFromBitsProg (n, E, pU, pV, bits, outPtr) {
  m := 0
  k := 0
  while k < E {
    b := mem[bits + k]
    if b == 1 {
      m := m + 1
    } else {
      skip
    }
    k := k + 1
  }
  mem[outPtr] := n
  mem[outPtr + 1] := m
  pos := outPtr + 2
  k := 0
  while k < E {
    b := mem[bits + k]
    if b == 1 {
      u := mem[pU + k]
      v := mem[pV + k]
      mem[pos] := u
      mem[pos + 1] := v
      pos := pos + 2
    } else {
      skip
    }
    k := k + 1
  }
  return pos
}

def emitGraphFromBitsSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (n, bits, cap) args => ⨆ (pU : ℕ) (pV : ℕ) (bitsPtr : ℕ) (outPtr : ℕ),
    let ps := allPairs n
    let H := graphOfBits n bits
    ⌜args = [n, ps.length, pU, pV, bitsPtr, outPtr] ∧
      bits.length = ps.length ∧
      H.encode.length ≤ cap ∧
      pU + ps.length < 2 ^ w ∧ pV + ps.length < 2 ^ w ∧
      bitsPtr + ps.length < 2 ^ w ∧ outPtr + cap < 2 ^ w ∧
      ps.length + 2 < 2 ^ w ∧ n + 2 < 2 ^ w⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.list bitsPtr bits *
    Assn.block outPtr cap
  post := fun (n, bits, cap) args endPtr => ⨆ (pU : ℕ) (pV : ℕ) (bitsPtr : ℕ) (outPtr : ℕ),
    let ps := allPairs n
    let H := graphOfBits n bits
    ⌜args = [n, ps.length, pU, pV, bitsPtr, outPtr] ∧ endPtr = outPtr + H.encode.length⌝ *
    Assn.list pU (ps.map Prod.fst) *
    Assn.list pV (ps.map Prod.snd) *
    Assn.list bitsPtr bits *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (cap - H.encode.length)

def emitGraphFromBitsCost (n : ℕ) : ℕ :=
  110 * (allPairs n).length + 120

set_option maxHeartbeats 800000 in
theorem emitGraphFromBits_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some emitGraphFromBitsProg) :
    Meets w prog f ((emitGraphFromBitsSpec w).withCost fun x _ => emitGraphFromBitsCost x.1) := by
  sep_enter ⟨n, bits, cap⟩ with hblen hcap hpUW hpVW hbitsW houtW hEW hnW
  wr_set ps := allPairs n
  wr_set H := graphOfBits n bits
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block (pre := [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
    Assn.list bitsPtr bits]) (post := []) fun out0 hout0 => ?_
  sep_step -- m := 0
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ) =>
      let k := st.1; let b_ := st.2
      ⟨[n, ps.length, pU, pV, bitsPtr, outPtr, (graphOfBitsPrefix n bits k).edges.length, k, b_, 0, 0, 0],
       k ≤ ps.length,
       35 * (ps.length - k) + (65 * ps.length + 75),
       [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
        Assn.list bitsPtr bits, Assn.list outPtr out0]⟩)
    (fun st => ps.length - st.1)
    from (0, 0)
    with ⟨k, b_⟩
  · have hk_lt : k < ps.length := by wr_omega
    have hstep := graphOfBitsPrefix_succ n bits hk_lt
    have hm_le : (graphOfBitsPrefix n bits k).edges.length ≤ k := by
      unfold graphOfBitsPrefix
      calc (((allPairs n).take k).zipIdx.filterMap _).length
          ≤ ((allPairs n).take k).zipIdx.length := List.length_filterMap_le ..
        _ = ((allPairs n).take k).length := List.length_zipIdx
        _ ≤ k := List.length_take_le k _
    sep_step -- b := mem[bits + k]
    sep_step -- if b == 1
    · have hb1 : (bits.getD k 0 == 1) = true := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [show bits[k]'(by wr_omega) = 1 by wr_omega]
      have hlen1 : (graphOfBitsPrefix n bits (k + 1)).edges.length =
          (graphOfBitsPrefix n bits k).edges.length + 1 := by rw [hstep, hb1]; simp
      sep_step -- m := m + 1
      sep_step -- k := k + 1
    · have hb0 : (bits.getD k 0 == 1) = false := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact beq_false_of_ne (by wr_omega)
      have hlen0 : (graphOfBitsPrefix n bits (k + 1)).edges.length =
          (graphOfBitsPrefix n bits k).edges.length := by rw [hstep, hb0]; simp
      sep_step -- skip
      sep_step -- k := k + 1
  · have hkeq : k = ps.length := by wr_omega
    subst hkeq
    have hm_eq : (graphOfBitsPrefix n bits ps.length).edges.length = H.m := by
      rw [graphOfBitsPrefix_full]; rfl
    have hH_len : H.encode.length = 2 + 2 * H.m := graph_encode_len_r H
    have hout_ge2 : 2 ≤ out0.length := by wr_omega
    sep_step -- mem[outPtr] := n
    sep_step -- mem[outPtr + 1] := m
    have hset2 : (out0.set 0 n).set 1 H.m = [n, H.m] ++ out0.drop 2 := by
      cases h : out0 with
      | nil => rw [h] at hout_ge2; simp at hout_ge2
      | cons a0 t0 =>
        cases t0 with
        | nil => rw [h] at hout_ge2; simp at hout_ge2
        | cons a1 t1 => simp
    sep_apply (show Assn.list outPtr ((out0.set 0 n).set 1 (graphOfBitsPrefix n bits ps.length).edges.length) =
        Assn.list outPtr ([n, H.m] ++ out0.drop 2) by rw [hm_eq, hset2])
    sep_step -- pos := outPtr + 2
    sep_step -- k := 0
    sep_while
      (fun (st2 : ℕ × ℕ × ℕ × ℕ × List ℕ) =>
        let k2 := st2.1; let b2 := st2.2.1; let u2 := st2.2.2.1; let v2 := st2.2.2.2.1; let remL := st2.2.2.2.2
        let ePref := (graphOfBitsPrefix n bits k2).edges.flatMap fun e => [e.1, e.2]
        ⟨[n, ps.length, pU, pV, bitsPtr, outPtr, H.m, k2, b2, outPtr + 2 + ePref.length, u2, v2],
         k2 ≤ ps.length ∧ 2 + ePref.length + remL.length = cap,
         60 * (ps.length - k2) + 25,
         [Assn.list pU (ps.map Prod.fst), Assn.list pV (ps.map Prod.snd),
          Assn.list bitsPtr bits, Assn.list outPtr ([n, H.m] ++ ePref ++ remL)]⟩)
      (fun st2 => ps.length - st2.1)
      from (0, b_, 0, 0, out0.drop 2)
      with ⟨k2, b2, u2, v2, remL⟩
    · have hk_lt : k2 < ps.length := by wr_omega
      have hstep := graphOfBitsPrefix_succ n bits hk_lt
      wr_set ePref := (graphOfBitsPrefix n bits k2).edges.flatMap fun e => [e.1, e.2]
      sep_step -- b := mem[bits + k]
      sep_step -- if b == 1
      · have hb1 : (bits.getD k2 0 == 1) = true := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simp [show bits[k2]'(by wr_omega) = 1 by wr_omega]
        have hflat_next : ((graphOfBitsPrefix n bits (k2 + 1)).edges.flatMap fun e => [e.1, e.2]) =
            ePref ++ [(ps[k2]'hk_lt).1, (ps[k2]'hk_lt).2] := by
          rw [hstep, hb1]; simp [ePref, ps]
        have hlen_le : ePref.length + 2 ≤ 2 * H.m := by
          have hsub_len : (graphOfBitsPrefix n bits (k2 + 1)).edges.length ≤ H.m := by
            have hH_edges : H.edges = (graphOfBitsPrefix n bits (allPairs n).length).edges :=
              congrArg Graph.edges (graphOfBitsPrefix_full n bits).symm
            have h1 : (allPairs n).take (k2 + 1) ++ (allPairs n).drop (k2 + 1) = allPairs n :=
              List.take_append_drop (k2 + 1) (allPairs n)
            have hzip : ((allPairs n).take (k2 + 1)).zipIdx ++ ((allPairs n).drop (k2 + 1)).zipIdx (k2 + 1) =
                (allPairs n).zipIdx := by
              conv_rhs => rw [← h1]
              rw [List.zipIdx_append, List.length_take, Nat.min_eq_left (by dsimp only [ps] at hk_lt; wr_omega)]; simp
            show (graphOfBitsPrefix n bits (k2 + 1)).edges.length ≤ H.edges.length
            rw [hH_edges]; unfold graphOfBitsPrefix
            rw [List.take_length, ← hzip, List.filterMap_append, List.length_append]; exact Nat.le_add_right ..
          have h2 : ∀ l : List (ℕ × ℕ), (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
            intro l; induction l with | nil => simp | cons _ t ih => simp [ih]; wr_omega
          have := h2 (graphOfBitsPrefix n bits (k2 + 1)).edges
          rw [hflat_next, List.length_append] at this; simp at this; wr_omega
        have hrem_ge2 : 2 ≤ remL.length := by wr_omega
        cases hrm : remL with
        | nil => rw [hrm] at hrem_ge2; simp at hrem_ge2
        | cons r0 rt =>
          cases rt with
          | nil => rw [hrm] at hrem_ge2; simp at hrem_ge2
          | cons r1 remNext =>
            have hset_uv : (([n, H.m] ++ ePref ++ (r0 :: r1 :: remNext)).set (2 + ePref.length) (ps[k2]'hk_lt).1).set
                (2 + ePref.length + 1) (ps[k2]'hk_lt).2 =
                [n, H.m] ++ (ePref ++ [(ps[k2]'hk_lt).1, (ps[k2]'hk_lt).2]) ++ remNext := by
              have hlen_p : ([n, H.m] ++ ePref).length = 2 + ePref.length := by simp; wr_omega
              rw [← hlen_p, list_set_append_head]
              have hre : [n, H.m] ++ ePref ++ (ps[k2]'hk_lt).1 :: r1 :: remNext =
                  ([n, H.m] ++ ePref ++ [(ps[k2]'hk_lt).1]) ++ r1 :: remNext := by simp [List.append_assoc]
              rw [hre, show ([n, H.m] ++ ePref).length + 1 = ([n, H.m] ++ ePref ++ [(ps[k2]'hk_lt).1]).length by simp,
                list_set_append_head]
              simp [List.append_assoc]
            sep_step; sep_step -- u := mem[pU + k]
            have hu_eq : u = (ps[k2]'hk_lt).1 := by rw [hu, List.getElem_map]
            subst hu_eq
            sep_step; sep_step -- v := mem[pV + k]
            have hv_eq : v = (ps[k2]'hk_lt).2 := by rw [hv, List.getElem_map]
            subst hv_eq
            sep_step; sep_step -- mem[pos] := u
            sep_step; sep_step -- mem[pos + 1] := v
            sep_apply (show Assn.list outPtr
                ((([n, H.m] ++ ePref ++ r0 :: r1 :: remNext).set (ePref.length + 2) (ps[k2]'hk_lt).1).set
                  (ePref.length + 3) (ps[k2]'hk_lt).2) =
                Assn.list outPtr ([n, H.m] ++ ((graphOfBitsPrefix n bits (k2 + 1)).edges.flatMap fun e => [e.1, e.2]) ++ remNext) by
              rw [show ePref.length + 2 = 2 + ePref.length by wr_omega,
                show ePref.length + 3 = 2 + ePref.length + 1 by wr_omega, hset_uv, hflat_next])
            sep_step -- pos := pos + 2
            sep_step -- k := k + 1
            · rw [hpos, hflat_next, List.length_append]; simp only [List.length_cons, List.length_nil]; wr_omega
            · rw [hflat_next, List.length_append]; simp only [List.length_cons, List.length_nil]
              rw [hrm, List.length_cons, List.length_cons] at hinv_1_1; wr_omega
      · have hb0 : (bits.getD k2 0 == 1) = false := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact beq_false_of_ne (by wr_omega)
        have hflat_eq : ((graphOfBitsPrefix n bits (k2 + 1)).edges.flatMap fun e => [e.1, e.2]) = ePref := by
          rw [hstep, hb0]; simp [ePref]
        sep_step -- skip
        sep_apply (show Assn.list outPtr ([n, H.m] ++ ePref ++ remL) =
            Assn.list outPtr ([n, H.m] ++ ((graphOfBitsPrefix n bits (k2 + 1)).edges.flatMap fun e => [e.1, e.2]) ++ remL) by
          rw [hflat_eq])
        sep_step -- k := k + 1
        · rw [hflat_eq]
        · rw [hflat_eq]; exact hinv_1_1
    · have hk2eq : k2 = ps.length := by wr_omega
      subst hk2eq
      have hfull_enc : [n, H.m] ++ ((graphOfBitsPrefix n bits ps.length).edges.flatMap fun e => [e.1, e.2]) =
          H.encode := by
        rw [graphOfBitsPrefix_full]; rfl
      sep_apply (show Assn.list outPtr ([n, H.m] ++ ((graphOfBitsPrefix n bits ps.length).edges.flatMap fun e => [e.1, e.2]) ++ remL) ≤
          Assn.list outPtr H.encode * Assn.block (outPtr + H.encode.length) (cap - H.encode.length) by
        rw [hfull_enc, Assn.list_append]
        refine Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block ?_)
        have := congrArg List.length hfull_enc; simp only [List.length_append, List.length_cons, List.length_nil] at this
        wr_omega)
      sep_step -- return pos
      · have := congrArg List.length hfull_enc
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        dsimp only [H] at this ⊢; wr_omega
    · simp [graphOfBitsPrefix_zero, hout0]; wr_omega
  · unfold emitGraphFromBitsCost; dsimp only [ps]; push_cast; wr_omega

/-! ## Section 3: `checkGraphMatchesProg` and `findRealizingGraphProg` -/

wram_def scanRowTableProg (specToRowP rowHasP : ℕ)
    (a, n, hMat, numRows, tblPtr, vecPtr, rowBuf, rScr) {
  pos := tblPtr
  idx := 0
  while idx < numRows {
    pos := specToRowP(a, pos, rowBuf)
    has := rowHasP(a, n, hMat, rowBuf, rScr)
    want := mem[vecPtr + idx]
    if has == want {
      idx := idx + 1
    } else {
      return 0
    }
  }
  return 1
}

/-- Checks whether `H` (represented by `hMat = flatAdjMat H`) matches `adjPtr` (when `checkAdj = 1`)
and `matchesFolio a d vec H` (scanning `rowTable a d` at `tblPtr`). -/
wram_def checkGraphMatchesProg (scanP : ℕ)
    (a, n, hMat, checkAdj, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr) {
  if checkAdj == 1 {
    i := 0
    while i < a {
      j := 0
      while j < a {
        e1 := mem[hMat + i * n + j]
        e2 := mem[adjPtr + i * a + j]
        if e1 == e2 {
          skip
        } else {
          return 0
        }
        j := j + 1
      }
      i := i + 1
    }
  } else {
    skip
  }
  res := scanP(a, n, hMat, numRows, tblPtr, vecPtr, rowBuf, rScr)
  return res
}

/-- Flat `a × a` `0`/`1` encoding of a boolean matrix `adjMat : ℕ → ℕ → Bool`. -/
def flatBoolMat (a : ℕ) (adjMat : ℕ → ℕ → Bool) : List ℕ :=
  (List.range a).flatMap fun i => (List.range a).map fun j => if adjMat i j then 1 else 0

theorem flatBoolMat_length (a : ℕ) (adjMat : ℕ → ℕ → Bool) : (flatBoolMat a adjMat).length = a * a := by
  unfold flatBoolMat
  rw [List.length_flatMap]
  have : ((List.range a).map fun i => ((List.range a).map fun j => if adjMat i j then 1 else 0).length) =
      List.replicate a a := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  rw [this, List.sum_replicate, smul_eq_mul]

theorem flatBoolMat_getElem (a : ℕ) (adjMat : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < a) (hj : j < a) :
    (flatBoolMat a adjMat)[i * a + j]'(by rw [flatBoolMat_length]; wr_nlinarith) =
      if adjMat i j then 1 else 0 := by
  have hlen_u : ∀ k ≤ a, ((List.range k).flatMap fun r => (List.range a).map fun c =>
      if adjMat r c then 1 else 0).length = k * a := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by wr_omega), List.length_map, List.length_range, Nat.add_mul, Nat.one_mul]
  have hsplit : List.range a = List.range i ++ i :: ((List.range (a - (i + 1))).map (i + 1 + ·)) := by
    have ha : a = i + (1 + (a - (i + 1))) := by wr_omega
    conv_lhs => rw [ha]
    rw [List.range_add, List.range_add]
    simp only [List.range_one, List.map_cons, List.map_map, List.cons_append, List.nil_append]
    congr 2; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; wr_omega
  unfold flatBoolMat
  have hEq : ((List.range a).flatMap fun r => (List.range a).map fun c => if adjMat r c then 1 else 0)[i * a + j]'(by
      rw [hlen_u a le_rfl]; wr_nlinarith) =
      (((List.range i ++ i :: ((List.range (a - (i + 1))).map (i + 1 + ·))).flatMap
        fun r => (List.range a).map fun c => if adjMat r c then 1 else 0))[i * a + j]'(by
        rw [← hsplit, hlen_u a le_rfl]; wr_nlinarith) := by
    congr 1; rw [hsplit]
  trans (((List.range i ++ i :: ((List.range (a - (i + 1))).map (i + 1 + ·))).flatMap
      fun r => (List.range a).map fun c => if adjMat r c then 1 else 0))[i * a + j]'(by
      rw [← hsplit, hlen_u a le_rfl]; wr_nlinarith)
  · exact hEq
  · simp only [List.flatMap_append, List.flatMap_cons]
    have hpref := hlen_u i (by wr_omega)
    rw [List.getElem_append_right (by wr_omega), List.getElem_append_left (by rw [List.length_map, List.length_range]; wr_omega),
      List.getElem_map, List.getElem_range]
    simp [hpref]

/-- Word-RAM specification for `checkGraphMatchesProg`. -/
def checkGraphMatchesSpec (w : ℕ) :
    Spec (ℕ × ℕ × Graph × ℕ × (ℕ → ℕ → Bool) × List Bool) where
  pre := fun (a, d, H, checkAdj, adjMat, vec) args => ⨆ (hMat : ℕ) (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (rowBuf : ℕ) (rScr : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, H.n, hMat, checkAdj, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr] ∧
      a ≤ H.n ∧ vec.length = numRows ∧ (checkAdj = 0 ∨ checkAdj = 1) ∧
      hMat + H.n * H.n < 2 ^ w ∧
      adjPtr + a * a < 2 ^ w ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + numRows < 2 ^ w ∧
      rowBuf + maxRowBufLen a d < 2 ^ w ∧
      rScr + rowHasModelScratch a H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧
      (a + d) * (a + d) * 2 + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block rowBuf (maxRowBufLen a d) *
    Assn.block rScr (rowHasModelScratch a H.n)
  post := fun (a, d, H, checkAdj, adjMat, vec) args res => ⨆ (hMat : ℕ) (adjPtr : ℕ) (tblPtr : ℕ)
      (vecPtr : ℕ) (rowBuf : ℕ) (rScr : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    let ok := if checkAdj = 1 then matchesFolioAndAdj a d vec adjMat H else matchesFolio a d vec H
    ⌜args = [a, H.n, hMat, checkAdj, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr] ∧
      res = (if ok then 1 else 0)⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list adjPtr (flatBoolMat a adjMat) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block rowBuf (maxRowBufLen a d) *
    Assn.block rScr (rowHasModelScratch a H.n)

/-- Per-candidate checking cost bound (independent of `G`, computable in `(a, d, n)`). -/
def checkGraphMatchesCost (a d n : ℕ) : ℕ :=
  let K := a + d
  let rowCostMax :=
    80 * (rowTable a d).length + 100 * K + 200 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100 + 20 * n +
      (K + 1) ^ n * (assignIsModelCost a n K (K * K) + gfOdomNextCost n + 50) + 250) + 80
  60 * (a * a) + 35 * a + (allCanonicalRowSpecs a d).length * rowCostMax + 250

private lemma rowSpec_encFlat_len_le_table {a d idx : ℕ}
    (hidx : idx < (allCanonicalRowSpecs a d).length) :
    ((allCanonicalRowSpecs a d)[idx]'hidx).encodeFlat.length ≤ (rowTable a d).length := by
  have hsplit : allCanonicalRowSpecs a d = (allCanonicalRowSpecs a d).take idx ++
      ((allCanonicalRowSpecs a d)[idx]'hidx) :: (allCanonicalRowSpecs a d).drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx (allCanonicalRowSpecs a d)]
    congr 1; exact List.drop_eq_getElem_cons hidx
  unfold rowTable; conv_rhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]; wr_omega

private lemma rowHasModelCost_le_bound {a d n : ℕ} (spec : RowSpec a d) :
    rowHasModelCost a n spec.toConcreteRow ≤
      20 * a + 50 * (a + d + a + 2) + 60 * (a + d) + 100 + 20 * n +
      (a + d + 1) ^ n * (assignIsModelCost a n (a + d) ((a + d) * (a + d)) + gfOdomNextCost n + 50) + 250 := by
  have hrN : spec.rN ≤ a + d := spec.rN_le
  have hrM : spec.rEdges.length ≤ (a + d) * (a + d) := rowSpec_rEdges_len_le spec
  have hlen_cr := rowSpec_toConcreteRow_enc_len_le spec
  have hlbl_len : (encLists spec.toConcreteRow.labels).length ≤ a + d + a + 2 := by
    have hvalid := spec.toConcreteRow_isValid
    have hgn : spec.toConcreteRow.graph.n = spec.rN := rfl
    have hlen : spec.toConcreteRow.labels.length = spec.rN := by rw [hvalid.2.1, hgn]
    have h1 : (encLists spec.toConcreteRow.labels).length = 1 + (spec.toConcreteRow.labels.flatMap encList).length := by
      simp [encLists]; wr_omega
    have hcard : ∀ u ≤ spec.rN, ((spec.toConcreteRow.labels.take u).flatMap encList).length =
        u + ((spec.toConcreteRow.labels.take u).flatMap id).length := by
      intro u; induction u with
      | zero => intro _; simp
      | succ u ih =>
        intro hu
        have hult : u < spec.toConcreteRow.labels.length := by wr_omega
        rw [List.take_succ_eq_append_getElem hult, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih (by wr_omega), encList, List.length_cons, id]; wr_omega
    have hfull := hcard spec.rN le_rfl
    rw [← hlen, List.take_length] at hfull
    have hnd : (spec.toConcreteRow.labels.flatMap id).Nodup := by
      have hgo : ∀ k ≤ spec.rN, ((spec.toConcreteRow.labels.take k).flatMap id).Nodup := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hklt : k < spec.toConcreteRow.labels.length := by wr_omega
          rw [List.take_succ_eq_append_getElem hklt, List.flatMap_append, List.flatMap_singleton,
            List.nodup_append]
          refine ⟨ih (by wr_omega), ?_, ?_⟩
          · rw [← List.getD_eq_getElem _ [] hklt]; exact (hvalid.2.2.1 k (by rw [hgn]; wr_omega)).1
          · intro x hx1 y hy2 hxy; subst hxy
            simp only [List.mem_flatMap, id] at hx1
            obtain ⟨l, hl, hxl⟩ := hx1; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
            have hj_lt : j < k := by simp only [List.length_take] at hj; wr_omega
            rw [List.getElem_take] at hxl
            rw [← List.getD_eq_getElem _ [] (by wr_omega)] at hxl
            rw [← List.getD_eq_getElem _ [] hklt] at hy2
            exact Finset.disjoint_left.mp (hvalid.2.2.2 j (by rw [hgn]; wr_omega) k (by rw [hgn]; wr_omega) (by wr_omega))
              (List.mem_toFinset.mpr hxl) (List.mem_toFinset.mpr hy2)
      have := hgo spec.rN le_rfl; rwa [← hlen, List.take_length] at this
    have hsub : (spec.toConcreteRow.labels.flatMap id).toFinset ⊆ Finset.range a := by
      intro x hx; simp only [List.mem_toFinset, List.mem_flatMap, id] at hx
      obtain ⟨l, hl, hxl⟩ := hx; obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
      rw [← List.getD_eq_getElem _ [] hu] at hxl
      exact Finset.mem_range.mpr ((hvalid.2.2.1 u (by rw [hgn]; wr_omega)).2 x hxl)
    have hflat_le : (spec.toConcreteRow.labels.flatMap id).length ≤ a := by
      rw [← List.toFinset_card_of_nodup hnd]; exact (Finset.card_le_card hsub).trans (by simp)
    wr_omega
  have hpow : (spec.rN + 1) ^ n ≤ (a + d + 1) ^ n := Nat.pow_le_pow_left (by wr_omega) n
  have hass : assignIsModelCost a n spec.rN spec.rEdges.length ≤
      assignIsModelCost a n (a + d) ((a + d) * (a + d)) := by
    unfold assignIsModelCost
    have h1 := Nat.mul_le_mul_right (branchConnCost n + 40) hrN
    have h2 := Nat.mul_le_mul_right (60 * n * n + 50 * n + 90) hrM
    wr_omega
  have hprod : (spec.rN + 1) ^ n * (assignIsModelCost a n spec.rN spec.rEdges.length + gfOdomNextCost n + 50) ≤
      (a + d + 1) ^ n * (assignIsModelCost a n (a + d) ((a + d) * (a + d)) + gfOdomNextCost n + 50) :=
    Nat.mul_le_mul hpow (by wr_omega)
  unfold rowHasModelCost fillLabelOfNameCost
  change 20 * a + 50 * (encLists spec.toConcreteRow.labels).length + 60 * spec.rN + 100 + 20 * n +
    (spec.rN + 1) ^ n * (assignIsModelCost a n spec.rN spec.rEdges.length + gfOdomNextCost n + 50) + 200 ≤ _
  wr_omega

def scanRowTableSpec (w : ℕ) : Spec (ℕ × ℕ × Graph × List Bool) where
  pre := fun (a, d, H, vec) args => ⨆ (hMat : ℕ) (tblPtr : ℕ) (vecPtr : ℕ) (rowBuf : ℕ) (rScr : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, H.n, hMat, numRows, tblPtr, vecPtr, rowBuf, rScr] ∧
      a ≤ H.n ∧ vec.length = numRows ∧
      hMat + H.n * H.n < 2 ^ w ∧
      tblPtr + (rowTable a d).length < 2 ^ w ∧
      vecPtr + numRows < 2 ^ w ∧
      rowBuf + maxRowBufLen a d < 2 ^ w ∧
      rScr + rowHasModelScratch a H.n < 2 ^ w ∧
      H.n + 2 < 2 ^ w ∧ a + d + 4 < 2 ^ w ∧
      (a + d) * (a + d) * 2 + 4 < 2 ^ w ∧ numRows + 2 < 2 ^ w⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block rowBuf (maxRowBufLen a d) *
    Assn.block rScr (rowHasModelScratch a H.n)
  post := fun (a, d, H, vec) args res => ⨆ (hMat : ℕ) (tblPtr : ℕ) (vecPtr : ℕ) (rowBuf : ℕ) (rScr : ℕ),
    let numRows := (allCanonicalRowSpecs a d).length
    ⌜args = [a, H.n, hMat, numRows, tblPtr, vecPtr, rowBuf, rScr] ∧
      res = (if matchesFolio a d vec H then 1 else 0)⌝ *
    Assn.list hMat (flatAdjMat H) *
    Assn.list tblPtr (rowTable a d) *
    Assn.list vecPtr (boolsToWords vec) *
    Assn.block rowBuf (maxRowBufLen a d) *
    Assn.block rScr (rowHasModelScratch a H.n)

def scanRowTableCost (a d n : ℕ) : ℕ :=
  let K := a + d
  let rowCostMax :=
    80 * (rowTable a d).length + 100 * K + 200 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100 + 20 * n +
      (K + 1) ^ n * (assignIsModelCost a n K (K * K) + gfOdomNextCost n + 50) + 250) + 80
  (allCanonicalRowSpecs a d).length * rowCostMax + 80

set_option maxHeartbeats 1200000 in
theorem scanRowTable_meets {w : ℕ} {prog : Program} {f specToRowP rowHasP : ℕ}
    (hp : prog.procs[f]? = some (scanRowTableProg specToRowP rowHasP))
    (hstr : Meets w prog specToRowP ((specToRowSpec w).withCost fun x _ => specToRowCost x.1.2))
    (hhas : Meets w prog rowHasP ((rowHasModelSpec w).withCost fun x _ => rowHasModelCost x.1 x.2.1.n x.2.2)) :
    Meets w prog f ((scanRowTableSpec w).withCost fun x _ => scanRowTableCost x.1 x.2.1 x.2.2.1.n) := by
  sep_enter ⟨a, d, H, vec⟩ with haH hvecLen hmatW htblW hvecW hrbW hrscrW hNW hadW hmW hnrW
  wr_set numRows := (allCanonicalRowSpecs a d).length
  wr_set K := a + d
  wr_set rowCostMax :=
    80 * (rowTable a d).length + 100 * K + 200 +
    (20 * a + 50 * (K + a + 2) + 60 * K + 100 + 20 * H.n +
      (K + 1) ^ H.n * (assignIsModelCost a H.n K (K * K) + gfOdomNextCost H.n + 50) + 250) + 80
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  have hvec_w_len : (boolsToWords vec).length = numRows := by rw [boolsToWords_length, hvecLen]
  sep_step -- pos := tblPtr
  sep_step -- idx := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let idx := st.1; let has_ := st.2.1; let want_ := st.2.2
      let off := (((allCanonicalRowSpecs a d).take idx).flatMap RowSpec.encodeFlat).length
      ⟨[a, H.n, hMat, numRows, tblPtr, vecPtr, rowBuf, rScr, tblPtr + off, idx, has_, want_],
       idx ≤ numRows ∧
         (∀ k (hk : k < numRows), k < idx →
           rowHasModelBool H a ((allCanonicalRowSpecs a d)[k]'hk).toConcreteRow = vec.getD k false),
       (numRows - idx) * rowCostMax + 35,
       [Assn.list hMat (flatAdjMat H), Assn.list tblPtr (rowTable a d),
        Assn.list vecPtr (boolsToWords vec),
        Assn.block rowBuf (maxRowBufLen a d), Assn.block rScr (rowHasModelScratch a H.n)]⟩)
    (fun st => numRows - st.1)
    from (0, 0, 0)
    with ⟨idx, has_, want_⟩
  · have hidx_lt : idx < numRows := by wr_omega
    wr_set spec := (allCanonicalRowSpecs a d)[idx]'hidx_lt
    wr_set pref := ((allCanonicalRowSpecs a d).take idx).flatMap RowSpec.encodeFlat
    wr_set suf := ((allCanonicalRowSpecs a d).drop (idx + 1)).flatMap RowSpec.encodeFlat
    have htbl_split : rowTable a d = pref ++ spec.encodeFlat ++ suf := by
      unfold rowTable
      have hs : allCanonicalRowSpecs a d = (allCanonicalRowSpecs a d).take idx ++
          spec :: (allCanonicalRowSpecs a d).drop (idx + 1) := by
        conv_lhs => rw [← List.take_append_drop idx (allCanonicalRowSpecs a d)]
        congr 1; exact List.drop_eq_getElem_cons hidx_lt
      conv_lhs => rw [hs]
      simp [pref, suf, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hnext_off : (((allCanonicalRowSpecs a d).take (idx + 1)).flatMap RowSpec.encodeFlat).length =
        pref.length + spec.encodeFlat.length := by
      rw [List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have hrejoin_tbl : Assn.list tblPtr pref * Assn.list (tblPtr + pref.length) spec.encodeFlat *
        Assn.list (tblPtr + pref.length + spec.encodeFlat.length) suf = Assn.list tblPtr (rowTable a d) := by
      rw [htbl_split, Assn.list_append, Assn.list_append, List.length_append, Nat.add_assoc]
    have hspec_len_le := rowSpec_encFlat_len_le_table hidx_lt
    have hcr_len_le := rowSpec_toConcreteRow_enc_len_le spec
    have hrN_le := spec.rN_le
    have hrM_le := rowSpec_rEdges_len_le spec
    have hsrcW_i : tblPtr + pref.length + spec.encodeFlat.length < 2 ^ w := by
      have := congrArg List.length htbl_split; simp only [List.length_append] at this; wr_omega
    sep_apply (congrArg (Assn.list tblPtr) htbl_split)
    sep_apply (Assn.list_append (a := tblPtr) (l₁ := pref ++ spec.encodeFlat) (l₂ := suf))
    sep_apply (Assn.list_append (a := tblPtr) (l₁ := pref) (l₂ := spec.encodeFlat))
    sep_apply (show Assn.list (tblPtr + (pref ++ spec.encodeFlat).length) suf =
        Assn.list (tblPtr + pref.length + spec.encodeFlat.length) suf by rw [List.length_append, Nat.add_assoc])
    have hm_spec : spec.rEdges.length * 2 + 4 < 2 ^ w := by dsimp only [K] at hmW; wr_omega
    sep_step from ((⟨(a, d), spec⟩ : Σ p : ℕ × ℕ, RowSpec p.1 p.2), maxRowBufLen a d) -- pos := specToRowP(a, pos, rowBuf)
    sep_apply hrejoin_tbl
    have hm_cr : spec.toConcreteRow.graph.m + 2 < 2 ^ w := by change spec.rEdges.length + 2 < 2 ^ w; wr_omega
    have hn_cr : spec.toConcreteRow.graph.n + 3 < 2 ^ w := by change spec.rN + 3 < 2 ^ w; wr_omega
    have hcr_val : spec.toConcreteRow.IsValid a := spec.toConcreteRow_isValid
    sep_step from (a, H, spec.toConcreteRow) -- has := rowHasP(...)
    sep_apply (show Assn.list rowBuf spec.toConcreteRow.encode *
        Assn.block (rowBuf + spec.toConcreteRow.encode.length) (maxRowBufLen a d - spec.toConcreteRow.encode.length) ≤
        Assn.block rowBuf (maxRowBufLen a d) by
      calc Assn.list rowBuf spec.toConcreteRow.encode *
            Assn.block (rowBuf + spec.toConcreteRow.encode.length) (maxRowBufLen a d - spec.toConcreteRow.encode.length)
          ≤ Assn.block rowBuf spec.toConcreteRow.encode.length *
            Assn.block (rowBuf + spec.toConcreteRow.encode.length) (maxRowBufLen a d - spec.toConcreteRow.encode.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = Assn.block rowBuf (spec.toConcreteRow.encode.length + (maxRowBufLen a d - spec.toConcreteRow.encode.length)) :=
            (Assn.block_add ..).symm
        _ = Assn.block rowBuf (maxRowBufLen a d) := by rw [Nat.add_sub_of_le hcr_len_le])
    sep_step -- want := mem[vecPtr + idx]
    have hwant_eq : (boolsToWords vec)[idx]'(by wr_omega) = if vec.getD idx false then 1 else 0 := by
      rw [boolsToWords_getElem vec (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    have hrc_le : specToRowCost spec + rowHasModelCost a H.n spec.toConcreteRow + 60 ≤ rowCostMax := by
      have h1 := rowHasModelCost_le_bound (n := H.n) spec
      have hspec_len_le : spec.encodeFlat.length ≤ (rowTable a d).length := by dsimp only [spec]; wr_omega
      unfold specToRowCost
      dsimp only [rowCostMax, K]
      wr_omega
    sep_step -- if has == want
    · have heq_b : rowHasModelBool H a spec.toConcreteRow = vec.getD idx false := by
        have hcond' : (if rowHasModelBool H a spec.toConcreteRow then 1 else 0) =
            (if vec.getD idx false then 1 else 0) := by rw [← hwant_eq, ← hwant]; wr_omega
        cases h1 : rowHasModelBool H a spec.toConcreteRow <;> cases h2 : vec.getD idx false
        · rfl
        · rw [h1, h2] at hcond'; simp at hcond'
        · rw [h1, h2] at hcond'; simp at hcond'
        · rfl
      sep_step -- idx := idx + 1
      · intro k hk hki_lt
        by_cases hki : k = idx
        · subst hki; exact heq_b
        · exact hinv_1 k hk (by wr_omega)
    · have hne_b : rowHasModelBool H a spec.toConcreteRow ≠ vec.getD idx false := by
        have hcond' : (if rowHasModelBool H a spec.toConcreteRow then 1 else 0) ≠
            (if vec.getD idx false then 1 else 0) := by rw [← hwant_eq, ← hwant]; wr_omega
        cases h1 : rowHasModelBool H a spec.toConcreteRow <;> cases h2 : vec.getD idx false
        · rw [h1, h2] at hcond'; simp at hcond'
        · simp
        · simp
        · rw [h1, h2] at hcond'; simp at hcond'
      have hmf : matchesFolio a d vec H = false := by
        unfold matchesFolio
        rw [Bool.eq_false_iff]; intro ht
        have h1 := List.all_eq_true.mp ht idx (List.mem_range.mpr hidx_lt)
        rw [List.getElem?_eq_getElem hidx_lt] at h1
        simp only [beq_iff_eq] at h1
        exact hne_b h1
      sep_step -- return 0
      · have hsubZ : ((numRows : ℤ) - ↑idx) * ↑rowCostMax = ((numRows : ℤ) - (↑idx + 1)) * ↑rowCostMax + ↑rowCostMax := by ring
        have hnn : (0 : ℤ) ≤ ((numRows : ℤ) - (↑idx + 1)) * ↑rowCostMax := mul_nonneg (by wr_omega) (by positivity)
        have hrcZ : (↑(specToRowCost spec) : ℤ) + ↑(rowHasModelCost a H.n spec.toConcreteRow) + 60 ≤ ↑rowCostMax := by
          exact_mod_cast hrc_le
        rw [hsubZ]; wr_omega
  · have hidxeq : idx = numRows := by wr_omega
    subst hidxeq
    have hmt : matchesFolio a d vec H = true := by
      unfold matchesFolio
      rw [List.all_eq_true]; intro k hk
      have hk_lt : k < numRows := List.mem_range.mp hk
      rw [List.getElem?_eq_getElem hk_lt]
      simp only [beq_iff_eq]
      exact hinv_1 k hk_lt hk_lt
    sep_step -- return 1
  · unfold scanRowTableCost
    dsimp only [numRows, rowCostMax, K]
    push_cast; simp only [sub_zero]; wr_omega

set_option maxHeartbeats 1200000 in
theorem checkGraphMatches_meets {w : ℕ} {prog : Program} {f scanP : ℕ}
    (hp : prog.procs[f]? = some (checkGraphMatchesProg scanP))
    (hscan : Meets w prog scanP ((scanRowTableSpec w).withCost fun x _ => scanRowTableCost x.1 x.2.1 x.2.2.1.n)) :
    Meets w prog f ((checkGraphMatchesSpec w).withCost fun x _ => checkGraphMatchesCost x.1 x.2.1 x.2.2.1.n) := by
  sep_enter ⟨a, d, H, checkAdj, adjMat, vec⟩ with haH hvecLen hca hmatW hadjW htblW hvecW hrbW hrscrW hNW hadW hmW hnrW
  wr_set numRows := (allCanonicalRowSpecs a d).length
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hmat_len : (flatAdjMat H).length = H.n * H.n := flatAdjMat_length H
  have hadj_len : (flatBoolMat a adjMat).length = a * a := flatBoolMat_length a adjMat
  sep_step -- if checkAdj == 1
  · have hca1 : checkAdj = 1 := by wr_omega
    subst hca1
    sep_step -- reassociate seq
    sep_step -- i := 0
    sep_while
      (fun (st : ℕ × ℕ × ℕ × ℕ) =>
        let i := st.1; let j_ := st.2.1; let e1_ := st.2.2.1; let e2_ := st.2.2.2
        ⟨[a, H.n, hMat, 1, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr,
          i, j_, e1_, e2_, 0],
         i ≤ a ∧ (∀ r < i, ∀ c < a, folioAdjBool H r c = adjMat r c),
         (a - i) * (55 * a + 30) + (scanRowTableCost a d H.n + 50),
         [Assn.list hMat (flatAdjMat H), Assn.list adjPtr (flatBoolMat a adjMat),
          Assn.list tblPtr (rowTable a d), Assn.list vecPtr (boolsToWords vec),
          Assn.block rowBuf (maxRowBufLen a d), Assn.block rScr (rowHasModelScratch a H.n)]⟩)
      (fun st => a - st.1)
      from (0, 0, 0, 0)
      with ⟨i, j_, e1_, e2_⟩
    · have hi_lt : i < a := by wr_omega
      sep_step -- j := 0
      sep_while
        (fun (st2 : ℕ × ℕ × ℕ) =>
          let j := st2.1; let e1_2 := st2.2.1; let e2_2 := st2.2.2
          ⟨[a, H.n, hMat, 1, adjPtr, numRows, tblPtr, vecPtr, rowBuf, rScr,
            i, j, e1_2, e2_2, 0],
           j ≤ a ∧ (∀ c < j, folioAdjBool H i c = adjMat i c),
           50 * (a - j) + 20 + (a - (i + 1)) * (55 * a + 30) + (scanRowTableCost a d H.n + 50),
           [Assn.list hMat (flatAdjMat H), Assn.list adjPtr (flatBoolMat a adjMat),
            Assn.list tblPtr (rowTable a d), Assn.list vecPtr (boolsToWords vec),
            Assn.block rowBuf (maxRowBufLen a d), Assn.block rScr (rowHasModelScratch a H.n)]⟩)
        (fun st2 => a - st2.1)
        from (0, e1_, e2_)
        with ⟨j, e1_2, e2_2⟩
      · have hj_lt : j < a := by wr_omega
        have hidx1 : i * H.n + j < H.n * H.n := by wr_nlinarith
        have hidx2 : i * a + j < a * a := by wr_nlinarith
        have hg1 := flatAdjMat_getElem H (by wr_omega : i < H.n) (by wr_omega : j < H.n)
        have hg2 := flatBoolMat_getElem a adjMat hi_lt hj_lt
        sep_step -- e1
        sep_step -- e2
        sep_step -- if e1 == e2
        · have heq_b : folioAdjBool H i j = adjMat i j := by
            have hcond' : (if folioAdjBool H i j then 1 else 0) = (if adjMat i j then 1 else 0) := by
              rw [← hg1, ← hg2]; wr_omega
            cases h1 : folioAdjBool H i j <;> cases h2 : adjMat i j <;> simp [h1, h2] at hcond' ⊢
          sep_step -- skip
          sep_step -- j := j + 1
          · intro c hc
            by_cases hcj : c = j
            · subst hcj; exact heq_b
            · exact hinv_2_1 c (by wr_omega)
        · have hne_b : folioAdjBool H i j ≠ adjMat i j := by
            have hcond' : (if folioAdjBool H i j then 1 else 0) ≠ (if adjMat i j then 1 else 0) := by
              rw [← hg1, ← hg2]; wr_omega
            cases h1 : folioAdjBool H i j <;> cases h2 : adjMat i j <;> simp [h1, h2] at hcond' ⊢
          have hmf : matchesFolioAndAdj a d vec adjMat H = false := by
            unfold matchesFolioAndAdj
            rw [Bool.and_eq_false_iff]; left
            rw [Bool.eq_false_iff]; intro ht
            have := List.all_eq_true.mp (List.all_eq_true.mp ht i (List.mem_range.mpr hi_lt)) j (List.mem_range.mpr hj_lt)
            exact hne_b (beq_iff_eq.mp this)
          sep_step -- return 0
          · have hnn : (0 : ℤ) ≤ ((a : ℤ) - (↑i + 1)) * (55 * ↑a + 30) := mul_nonneg (by wr_omega) (by positivity)
            wr_omega
      · have hjeq : j = a := by wr_omega
        subst j
        sep_step -- i := i + 1
        · intro r hr c hc
          by_cases hri : r = i
          · subst hri; exact hinv_2_1 c hc
          · exact hinv_1 r (by wr_omega) c hc
    · have hieq : i = a := by wr_omega
      subst i
      sep_step from (a, d, H, vec) -- res := scanP(...)
      have hok_eq : matchesFolioAndAdj a d vec adjMat H = matchesFolio a d vec H := by
        unfold matchesFolioAndAdj
        have ha_all : ((List.range a).all fun r => (List.range a).all fun c => folioAdjBool H r c == adjMat r c) = true := by
          simp only [List.all_eq_true, List.mem_range, beq_iff_eq]; exact hinv_1
        rw [ha_all, Bool.true_and]
      sep_step -- return res
    · unfold checkGraphMatchesCost scanRowTableCost
      have h0 : ((a : ℤ) - 0) * (55 * ↑a + 30) = 55 * (↑a * ↑a) + 30 * ↑a := by ring
      have hnn : (0 : ℤ) ≤ ↑a * ↑a := by positivity
      push_cast; rw [h0]; wr_omega
  · have hca0 : checkAdj = 0 := by wr_omega
    subst hca0
    sep_step -- skip
    sep_step from (a, d, H, vec) -- res := scanP(...)
    sep_step -- return res
    · unfold checkGraphMatchesCost scanRowTableCost; push_cast; wr_omega

end MinorDecomp
