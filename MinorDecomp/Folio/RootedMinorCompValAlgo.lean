module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.GlueAlgoMath
public import MinorDecomp.Society.CompactAlgoLoop
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 14.1 Value-Mode Component Loop (`RootedMinorCompValAlgo`)

Implements and verifies the per-component recursion loop for **Lemma 14.1 (`RootedMinor`)** in
value mode (`d = 0`, arity `a ≥ 1`, Section 14):

1. `fillRangeProg`: writes `[0, 1, …, n - 1] = List.range n` into a free buffer of length `n`.
2. `updateMaxProg`: updates `mem[ptr] := max mem[ptr] v` in `O(1)` time.
3. `rmValBuildPieceProg`: builds `P_c.encode` (`bucketPieceGraph G L N numC c`) and
   `X_c = List.range s` (`s = (N c).length`) at `hp`, returning `hpRec = hp + P_c.encode.length + s`.
4. `rmValOneProg`: handles one component `c < numC`, invoking the recursive value-mode oracle
   `recValP` (meeting `(rootedGraphSpec w m T_val).below _ a`) on `(P_c, List.range s)`, emitting
   mapped edges of the bounded replacement `H_c` into `outE` via `emitReplacement`, and updating
   `[curN, curM, hp, eMax]` in `stPtr[0..3]`.
5. `rmValLoopProg`: iterates `rmValOneProg` over `c = 0, …, numC - 1` to assemble
   `J = compactGraph C_R numC N embR H_rep` together with the runtime maximum order `eMax` of
   the replacement graphs.
6. `rmCompValMod`: deterministic linkable `Module String`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

private lemma pure_eq_one' {P : Prop} (h : P) : (⌜P⌝ : Assn) = 1 := by
  simp [h]

private lemma free_le_gc (a n : ℕ) : Assn.free a n ≤ Assn.gc :=
  (Assn.noDebt_list a (List.replicate n 0)).le_gc

/-! ## Section 1: `fillRangeProg` and `updateMaxProg` -/

/-- Writes `[0, 1, …, n - 1]` into `[dst, dst + n)`. -/
wram_def fillRangeProg (dst, n) {
  i := 0
  while i < n {
    mem[dst + i] := i
    i := i + 1
  }
  return 0
}

def fillRangeSpec (w : ℕ) : Spec ℕ where
  pre := fun n args => ⨆ dst : ℕ,
    ⌜args = [dst, n] ∧ dst + n < 2 ^ w ∧ n + 2 < 2 ^ w⌝ *
    Assn.free dst n
  post := fun n args res => ⨆ dst : ℕ,
    ⌜args = [dst, n] ∧ res = 0⌝ *
    Assn.list dst (List.range n)

def fillRangeCost (n : ℕ) : ℕ := 25 * n + 20

theorem fillRange_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some fillRangeProg) :
    Meets w prog f ((fillRangeSpec w).withCost fun n _ => fillRangeCost n) := by
  sep_enter n with hdstW hnW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.free dst n = Assn.list dst (Wram.padList n (List.range 0)) by
    simp [Assn.free, Wram.padList])
  sep_step -- i := 0
  sep_while
    (fun (i : ℕ) =>
      ⟨[dst, n, i], i ≤ n, 22 * (n - i) + 10,
       [Assn.list dst (Wram.padList n (List.range i))]⟩)
    (fun i => n - i)
    from 0
    with i
  · have hi : i < n := by wr_omega
    have hlen : (Wram.padList n (List.range i)).length = n :=
      Wram.length_padList (by simp; wr_omega)
    sep_step -- mem[dst + i] := i
    sep_step -- i := i + 1
    · have h1 := Wram.padList_set_append (cap := n) (xs := List.range i) (by simp; wr_omega) i
      simp only [List.length_range] at h1
      rw [h1, ← List.range_succ]
  · have hi : i = n := by wr_omega
    rw [hi]
    sep_apply (show Assn.list dst (Wram.padList n (List.range n)) = Assn.list dst (List.range n) by
      simp [Wram.padList])
    sep_step -- return 0
  · unfold fillRangeCost; wr_omega

/-- Updates `mem[ptr] := max mem[ptr] v`. -/
wram_def updateMaxProg (ptr, v) {
  cur := mem[ptr]
  if cur < v {
    mem[ptr] := v
    return 0
  } else {
    return 0
  }
}

def updateMaxSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (cur, v) args => ⨆ ptr : ℕ,
    ⌜args = [ptr, v] ∧ ptr < 2 ^ w ∧ cur < 2 ^ w ∧ v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    (ptr ↦ cur)
  post := fun (cur, v) args res => ⨆ ptr : ℕ,
    ⌜args = [ptr, v] ∧ res = 0⌝ *
    (ptr ↦ max cur v)

theorem updateMax_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some updateMaxProg) :
    Meets w prog f ((updateMaxSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨cur, v⟩ with hptrW hcurW hvW hw1
  sep_step -- cur := mem[ptr]
  by_cases hlt : cur < v
  · sep_step -- if cur < v (then)
    sep_step -- mem[ptr] := v
    sep_apply (show (ptr ↦ v) = (ptr ↦ max cur v) by rw [Nat.max_eq_right (Nat.le_of_lt hlt)])
    sep_step -- return 0
  · sep_step -- if cur < v (else)
    sep_apply (show (ptr ↦ cur) = (ptr ↦ max cur v) by rw [Nat.max_eq_left (by wr_omega)])
    sep_step -- return 0

/-! ## Section 2: `rmValBuildPieceProg` -/

/-- Builds `P_c.encode` at `hp` and `List.range s` at `hp + P_c.encode.length`, returning
`hp + P_c.encode.length + s`. -/
wram_def rmValBuildPieceProg (writeLidP emitPcP fillRangeP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, c, hp) {
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  vo0 := mem[voff + c]
  cv := mem[voff + c + 1] - vo0
  eo0 := mem[eoff + c]
  ce := mem[eoff + c + 1] - eo0
  d1 := writeLidP(nlist, no0, s, vlist, vo0, cv, lid)
  d2 := emitPcP(e, elist, eo0, ce, lid, s + cv, hp)
  xPtr := hp + 2 + ce + ce
  d3 := fillRangeP(xPtr, s)
  return xPtr + s
}

def rmValBuildPieceSpace (P : Graph) (s : ℕ) : ℕ :=
  2 + (P.m + P.m) + s

def rmValBuildPieceCost (P : Graph) (s : ℕ) : ℕ :=
  45 * P.n + 80 * P.m + 25 * s + 220

def RmValBuildPiecePre (w : ℕ) (G : Graph) (R : Finset ℕ) (numC : ℕ)
    (L : List ℕ) (N : ℕ → List ℕ) (lid : List ℕ) (c hp : ℕ) : Prop :=
  G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧ c < numC ∧
  lid.length = G.n ∧ G.n + 2 < 2 ^ w ∧ (N c).length + 2 < 2 ^ w ∧
  hp + rmValBuildPieceSpace (bucketPieceGraph G L N numC c) (N c).length < 2 ^ w ∧
  2 < 2 ^ w

def rmValBuildPieceSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, c, hp) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ) (lidPtr : ℕ),
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, c, hp] ∧
      RmValBuildPiecePre w G R numC L N lid c hp⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid *
    Assn.free hp (rmValBuildPieceSpace P s)
  post := fun (G, _R, numC, L, N, _lid, c, hp) args hpRec =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ) (lidPtr : ℕ)
      (lid' : List ℕ),
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, c, hp] ∧
      hpRec = hp + P.encode.length + s ∧ lid'.length = G.n⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' *
    Assn.list hp P.encode *
    Assn.list (hp + P.encode.length) (List.range s)

private lemma offsets_getElem_start' (n : ℕ) (G : ℕ → List ℕ) {c : ℕ} (hc : c < n) :
    (offsets n G)[c]'(by rw [length_offsets]; wr_omega) = start G c ∧
    (offsets n G)[c + 1]'(by rw [length_offsets]; wr_omega) = start G c + (G c).length := by
  have h1 : (offsets n G)[c]'(by rw [length_offsets]; wr_omega) = start G c := by
    simp [offsets, List.getElem_map, List.getElem_range]
  have h2 : (offsets n G)[c + 1]'(by rw [length_offsets]; wr_omega) = start G (c + 1) := by
    simp [offsets, List.getElem_map, List.getElem_range]
  rw [start_succ] at h2
  exact ⟨h1, h2⟩

theorem rm_pieceEdgeIds_endpoints_mem {G : Graph} (hG : G.IsValid) {R : Finset ℕ} {numC : ℕ}
    {L : List ℕ} {N : ℕ → List ℕ} (hComp : Wram.IsCompOff G (R : Set ℕ) numC L N)
    {c : ℕ} (hc : c < numC) :
    ∀ j ∈ pieceEdgeIds G L numC c, j < G.m ∧
      (G.edges.getD j (0, 0)).1 ∈ N c ++ pieceVerts L G.n numC c ∧
      (G.edges.getD j (0, 0)).2 ∈ N c ++ pieceVerts L G.n numC c := by
  have hnumC_le : numC ≤ G.n := hComp.2.1
  have hLu_eq := hComp.2.2.1
  have hLnot := hComp.2.2.2.1
  have hNspec := (hComp.2.2.2.2.2.2.2 c hc).2
  intro j hj
  have hj' := (mem_pieceEdgeIds_iff G L numC hc).mp hj
  have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj'.1]; exact List.getElem_mem hj'.1
  have hlt := hG _ he_mem
  have hown := hj'.2
  unfold edgeOwner at hown
  rcases heq : G.edges.getD j (0, 0) with ⟨u, v⟩
  rw [heq] at hlt hown he_mem
  refine ⟨hj'.1, ?_, ?_⟩
  · by_cases hlu : L.getD u 0 < numC
    · simp only [hlu, ↓reduceIte] at hown
      exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.1, hown⟩)
    · simp only [hlu, ↓reduceIte] at hown
      by_cases hlv : L.getD v 0 < numC
      · simp only [hlv, ↓reduceIte] at hown
        have huR : u ∈ (R : Set ℕ) := by
          by_contra hnot; exact hlu (hLnot u hlt.1 hnot)
        have hvR : v ∉ (R : Set ℕ) := fun hvR => by rw [hLu_eq v hlt.2 hvR] at hlv; wr_omega
        have hne : u ≠ v := fun he => hvR (he ▸ huR)
        exact List.mem_append_left _ ((hNspec u).mpr ⟨hlt.1, huR, v, hlt.2, hvR, hown,
          ⟨hne.symm, (u, v), he_mem, Or.inr ⟨rfl, rfl⟩⟩⟩)
      · simp only [hlv, ↓reduceIte] at hown; wr_omega
  · by_cases hlv : L.getD v 0 < numC
    · by_cases hlu : L.getD u 0 < numC
      · simp only [hlu, ↓reduceIte] at hown
        have huR : u ∉ (R : Set ℕ) := fun huR => by rw [hLu_eq u hlt.1 huR] at hlu; wr_omega
        have hvR : v ∉ (R : Set ℕ) := fun hvR => by rw [hLu_eq v hlt.2 hvR] at hlv; wr_omega
        have hLv_eq : L.getD v 0 = c := by
          by_cases huv : u = v
          · rw [← huv]; exact hown
          · have hadj : G.adj.Adj u v := ⟨huv, (u, v), he_mem, Or.inl ⟨rfl, rfl⟩⟩
            have hr : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ (R : Set ℕ)}).Reachable
                ⟨u, hlt.1, huR⟩ ⟨v, hlt.2, hvR⟩ :=
              SimpleGraph.Adj.reachable (by exact hadj)
            exact ((hComp.2.2.2.2.1 u hlt.1 huR v hlt.2 hvR).mpr hr).symm.trans hown
        exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hLv_eq⟩)
      · simp only [hlu, hlv, ↓reduceIte] at hown
        exact List.mem_append_right _ ((mem_pieceVerts_iff L G.n numC hc).mpr ⟨hlt.2, hown⟩)
    · by_cases hlu : L.getD u 0 < numC
      · simp only [hlu, ↓reduceIte] at hown
        have hvR : v ∈ (R : Set ℕ) := by
          by_contra hnot; exact hlv (hLnot v hlt.2 hnot)
        have huR : u ∉ (R : Set ℕ) := fun huR => by rw [hLu_eq u hlt.1 huR] at hlu; wr_omega
        have hne : u ≠ v := fun he => huR (he ▸ hvR)
        exact List.mem_append_left _ ((hNspec v).mpr ⟨hlt.2, hvR, u, hlt.1, huR, hown,
          ⟨hne, (u, v), he_mem, Or.inl ⟨rfl, rfl⟩⟩⟩)
      · simp only [hlu, hlv, ↓reduceIte] at hown; wr_omega

theorem rmValBuildPiece_meets {w : ℕ} {prog : Program} {f writeLidP emitPcP fillRangeP : ℕ}
    (hproc : prog.procs[f]? = some (rmValBuildPieceProg writeLidP emitPcP fillRangeP))
    (hwrite : Meets w prog writeLidP ((writeLocalIdsSpec w).withCost fun x _ =>
      45 * ((x.2.1 x.2.2.2.1).length + (x.2.2.1 x.2.2.2.1).length) + 45))
    (hemitPc : Meets w prog emitPcP ((emitPieceGraphSpec w).withCost fun x _ =>
      80 * (pieceEdgeIds x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).length + 40))
    (hfillR : Meets w prog fillRangeP ((fillRangeSpec w).withCost fun n _ => fillRangeCost n)) :
    Meets w prog f ((rmValBuildPieceSpec w).withCost fun x _ =>
      rmValBuildPieceCost (bucketPieceGraph x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.1)
        (x.2.2.2.2.1 x.2.2.2.2.2.2.1).length) := by
  sep_enter ⟨G, R, numC, L, N, lid, c, hp⟩ with hpre
  rcases hpre with ⟨hG, hComp, hc, hlid_len, hGnW, hsW, hhpW, hw2⟩
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  wr_set V := adjOf (vertPairs L G.n numC)
  wr_set E := adjOf (edgePairs G L numC)
  have hc1 : c < numC + 1 := by wr_omega
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hVoff_len : (offsets (numC + 1) V).length = numC + 2 := length_offsets (numC + 1) V
  have hEoff_len : (offsets (numC + 1) E).length = numC + 2 := length_offsets (numC + 1) E
  have hNoff := offsets_getElem_start' numC N hc
  have hVoff := offsets_getElem_start' (numC + 1) V hc1
  have hEoff := offsets_getElem_start' (numC + 1) E hc1
  sep_apply (adj_eq noff nlist numC N).symm
  sep_apply (adj_eq voff vlist (numC + 1) V).symm
  sep_apply (adj_eq eoff elist (numC + 1) E).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_step -- vo0
  rw [hVoff.1] at hvo0; subst hvo0
  sep_step -- cv
  rw [hVoff.2] at hcv; simp only [Nat.add_sub_cancel_left] at hcv; subst hcv
  sep_step -- eo0
  rw [hEoff.1] at heo0; subst heo0
  sep_step -- ce
  rw [hEoff.2] at hce; simp only [Nat.add_sub_cancel_left] at hce; subst hce
  wr_set cv := (V c).length
  wr_set ce := (E c).length
  have hVc_eq : V c = pieceVerts L G.n numC c := rfl
  have hEc_eq : E c = pieceEdgeIds G L numC c := rfl
  have hP_n : P.n = s + cv := by simp [P, bucketPieceGraph, s, cv, hVc_eq]
  have hP_m : P.m = ce := by simp [P, bucketPieceGraph, Graph.m, ce, hEc_eq]
  have hP_enc : P.encode.length = 2 + (ce + ce) := by rw [graph_encode_length, hP_m]; wr_omega
  have hP_nm_le : P.n ≤ G.n ∧ P.m ≤ G.m := bucketPieceGraph_n_m_le hComp hc
  have hN_lt_G : ∀ x ∈ N c, x < lid.length := fun x hx => by
    rw [hlid_len]; exact ((hComp.2.2.2.2.2.2.2 c hc).2 x).mp hx |>.1
  have hV_lt_G : ∀ x ∈ V c, x < lid.length := fun x hx => by
    rw [hlid_len]; exact ((mem_pieceVerts_iff L G.n numC hc).mp hx).1
  sep_step from (numC, N, V, c, lid) -- writeLidP
  sep_apply adj_eq noff nlist numC N
  sep_apply adj_eq voff vlist (numC + 1) V
  have hNV_disj : List.Disjoint (N c) (V c) := by
    have hnumC_le : numC ≤ G.n := hComp.2.1
    intro v hvN hvV
    have hvR : v ∈ (R : Set ℕ) := ((hComp.2.2.2.2.2.2.2 c hc).2 v).mp hvN |>.2.1
    have hV' := (mem_pieceVerts_iff L G.n numC hc).mp hvV
    rw [hComp.2.2.1 v hV'.1 hvR] at hV'; wr_omega
  have hN_nd : (N c).Nodup := (hComp.2.2.2.2.2.2.2 c hc).1
  have hV_nd : (V c).Nodup := pieceVerts_nodup L G.n numC hc
  have hlid'_len0 : (setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv).length = G.n := by
    simp only [length_setIdsStep, hlid_len]
  have hlid'_idx0 : ∀ v ∈ N c ++ V c,
      (setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv).getD v 0 = (N c ++ V c).idxOf v := by
    have hV_lt' : ∀ x ∈ V c, x < (setIdsStep lid (N c) 0 s).length := by
      intro x hx; rw [length_setIdsStep]; exact hV_lt_G x hx
    intro v hv
    rcases List.mem_append.mp hv with hvN | hvV
    · have hnotV : v ∉ V c := fun h => hNV_disj hvN h
      have hstep2 := setIdsStep_getD_notMem (lid := setIdsStep lid (N c) 0 s) (xs := V c)
        (base := s) (r := cv) (v := v) hV_lt' le_rfl hnotV
      have hidx_lt : (N c).idxOf v < s := List.idxOf_lt_length_of_mem hvN
      have h1 : (setIdsStep lid (N c) 0 s).getD v 0 = 0 + (N c).idxOf v := by
        have := setIdsStep_getD_mem (lid := lid) (xs := N c) (base := 0) (r := s)
          hN_nd hN_lt_G le_rfl hidx_lt
        rw [getD_idxOf_of_mem hvN] at this; exact this
      rw [hstep2, h1, Nat.zero_add, List.idxOf_append_of_mem hvN]
    · have hnotN : v ∉ N c := fun h => hNV_disj h hvV
      have hidx_lt : (V c).idxOf v < cv := List.idxOf_lt_length_of_mem hvV
      have h2 := setIdsStep_getD_mem (lid := setIdsStep lid (N c) 0 s) (xs := V c) (base := s)
        (r := cv) hV_nd hV_lt' le_rfl hidx_lt
      rw [getD_idxOf_of_mem hvV] at h2
      rw [h2, List.idxOf_append_of_notMem hnotN]
  generalize hlid'_def : setIdsStep (setIdsStep lid (N c) 0 s) (V c) s cv = lid' at hlid'_len0 hlid'_idx0 ⊢
  clear hlid'_def
  have hE_mem := rm_pieceEdgeIds_endpoints_mem hG hComp hc
  have hNV_len_eq : (N c ++ pieceVerts L G.n numC c).length = s + cv := by simp [s, cv, hVc_eq]
  have hhpW' : hp + (2 + (ce + ce)) + s < 2 ^ w := by
    unfold rmValBuildPieceSpace at hhpW; rw [← hP_m]; wr_omega
  sep_apply (show Assn.free hp (rmValBuildPieceSpace P s) =
      Assn.list hp (List.replicate (2 + (ce + ce)) 0) * Assn.free (hp + (2 + (ce + ce))) s by
    unfold rmValBuildPieceSpace; rw [hP_m, free_split]; rfl)
  sep_step from (G, L, N, numC, c, lid') -- emitPcP
  sep_apply adj_eq eoff elist (numC + 1) E
  sep_step -- xPtr := hp + 2 + ce + ce
  have hxPtr_eq : xPtr = hp + (2 + (ce + ce)) := by wr_omega
  subst hxPtr_eq
  sep_step from s -- fillRangeP
  sep_apply (show Assn.list (hp + (2 + (ce + ce))) (List.range s) =
      Assn.list (hp + P.encode.length) (List.range s) by rw [hP_enc])
  have hcr : (45 * (s + cv) + 45 : ℤ) + (80 * ce + 40) + (fillRangeCost s : ℤ) + 100 ≤
      (rmValBuildPieceCost P s : ℤ) := by
    unfold rmValBuildPieceCost fillRangeCost; rw [hP_n, hP_m]; push_cast; wr_omega
  sep_step -- return xPtr + s
  all_goals (dsimp only [P, s, cv, ce, hEc_eq] at hP_enc hcr ⊢; wr_omega)

/-! ## Section 3: Budgets and `rmValOneProg` -/

/-- Worst-case replacement order bound `m s` across all recursive arities `s < a`. -/
def rmValMaxBound (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  (Finset.range a).sup m

theorem le_rmValMaxBound {m : ℕ → ℕ} {s a : ℕ} (hs : s < a) :
    m s ≤ rmValMaxBound m a :=
  Finset.le_sup (f := m) (Finset.mem_range.mpr hs)

/-- Worst-case recursive value-mode budget across all arities `s < a`. -/
def rmValSubBudget (T_val : ℕ × ℕ → ℕ → ℕ) (a N : ℕ) : ℕ :=
  (Finset.range a).sup fun s => T_val (s, 0) N

theorem le_rmValSubBudget {T_val : ℕ × ℕ → ℕ → ℕ} {s a N : ℕ} (hs : s < a) :
    T_val (s, 0) N ≤ rmValSubBudget T_val a N :=
  Finset.le_sup (f := fun i => T_val (i, 0) N) (Finset.mem_range.mpr hs)

/-- Space allocated by `rmValOneProg` on component piece of size `sz`. -/
def rmValOneSpace (T_sub : ℕ → ℕ) (a sz : ℕ) : ℕ :=
  2 + 2 * sz + a + T_sub sz

/-- Step cost of `rmValOneProg` on component piece of size `sz` with order bound `M`. -/
def rmValOneCost (T_sub : ℕ → ℕ) (M a sz : ℕ) : ℕ :=
  T_sub sz + 110 * sz + 110 * (M * M) + 30 * a + 480

/-- Remaining heap space for components `c, …, numC - 1`. -/
def rmValLoopRemSpace (T_sub : ℕ → ℕ) (a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC c : ℕ) : ℕ :=
  ((List.range numC).drop c).foldr
    (fun i acc => rmValOneSpace T_sub a (bucketPieceGraph G L N numC i).size + acc) 0

/-- Remaining step cost for components `c, …, numC - 1`. -/
def rmValLoopRemCost (T_sub : ℕ → ℕ) (M a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC c : ℕ) : ℕ :=
  ((List.range numC).drop c).foldr
    (fun i acc => rmValOneCost T_sub M a (bucketPieceGraph G L N numC i).size + acc) 0

theorem rmValLoopRemSpace_end (T_sub : ℕ → ℕ) (a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC : ℕ) :
    rmValLoopRemSpace T_sub a G L N numC numC = 0 := by
  simp [rmValLoopRemSpace, List.drop_of_length_le]

theorem rmValLoopRemCost_end (T_sub : ℕ → ℕ) (M a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC : ℕ) :
    rmValLoopRemCost T_sub M a G L N numC numC = 0 := by
  simp [rmValLoopRemCost, List.drop_of_length_le]

theorem rmValLoopRemSpace_succ (T_sub : ℕ → ℕ) (a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) {numC c : ℕ} (hc : c < numC) :
    rmValLoopRemSpace T_sub a G L N numC c =
      rmValOneSpace T_sub a (bucketPieceGraph G L N numC c).size +
        rmValLoopRemSpace T_sub a G L N numC (c + 1) := by
  unfold rmValLoopRemSpace
  have hdrop : (List.range numC).drop c = c :: (List.range numC).drop (c + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
  rw [hdrop, List.foldr_cons]

theorem rmValLoopRemCost_succ (T_sub : ℕ → ℕ) (M a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) {numC c : ℕ} (hc : c < numC) :
    rmValLoopRemCost T_sub M a G L N numC c =
      rmValOneCost T_sub M a (bucketPieceGraph G L N numC c).size +
        rmValLoopRemCost T_sub M a G L N numC (c + 1) := by
  unfold rmValLoopRemCost
  have hdrop : (List.range numC).drop c = c :: (List.range numC).drop (c + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hc]), List.getElem_range]
  rw [hdrop, List.foldr_cons]

/-- Handles one component `c < numC` in value mode: builds `(P_c, List.range s)`, invokes
`recValP`, emits mapped edges into `outE`, and updates `[curN, curM, hp, eMax]` in `stPtr[0..3]`. -/
wram_def rmValOneProg (buildPcP recValP emitRepP updMaxP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c) {
  hp := mem[stPtr + 2]
  hpRec := buildPcP(e, noff, nlist, voff, vlist, eoff, elist, lid, c, hp)
  no0 := mem[noff + c]
  s := mem[noff + c + 1] - no0
  xPtr := hpRec - s
  hpNext := recValP(hp, xPtr, s, hpRec)
  hPtr := mem[hpRec]
  hn := mem[hPtr]
  curN := mem[stPtr]
  curM := mem[stPtr + 1]
  newM := emitRepP(hPtr, s, nlist, no0, embR, outE, curN, curM)
  mem[stPtr] := curN + (hn - s)
  mem[stPtr + 1] := newM
  mem[stPtr + 2] := hpNext
  d := updMaxP(stPtr + 3, hn)
  return 0
}

def RmValOnePre (w a : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ)
    (G : Graph) (R : Finset ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (lid embRList : List ℕ) (c : ℕ) (es : List (ℕ × ℕ)) (cap curN hp eMax r : ℕ) : Prop :=
  let M := rmValMaxBound m a
  let T_sub := rmValSubBudget T_val a
  let P := bucketPieceGraph G L N numC c
  G.IsValid ∧ Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  c < numC ∧ (N c).length < a ∧ lid.length = G.n ∧
  (∀ x ∈ N c, x < embRList.length) ∧
  es.length + M * M ≤ cap ∧ cap + 2 < 2 ^ w ∧
  curN + M < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧
  eMax ≤ M ∧ M + 2 < 2 ^ w ∧
  hp + rmValOneSpace T_sub a P.size + r < 2 ^ w ∧ 2 < 2 ^ w

def rmValOneSpec (w a : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ ×
          ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, eMax, r) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ),
    let T_sub := rmValSubBudget T_val a
    let P := bucketPieceGraph G L N numC c
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] ∧
      RmValOnePre w a m T_val G R numC L N lid embRList c es cap curN hp eMax r⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells es)) *
    (stPtr ↦ curN) * (stPtr + 1 ↦ es.length) * (stPtr + 2 ↦ hp) * (stPtr + 3 ↦ eMax) *
    Assn.free hp (rmValOneSpace T_sub a P.size + r)
  post := fun (G, _R, numC, L, N, _lid, embRList, c, es, cap, curN, hp, eMax, r) args res =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ)
      (H : Graph) (lid' : List ℕ) (hpNext : ℕ),
    let T_sub := rmValSubBudget T_val a
    let P := bucketPieceGraph G L N numC c
    let s := (N c).length
    let mapped := mapRepEdges N (fun x => embRList.getD x 0) c curN H
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] ∧ res = 0 ∧
      lid'.length = G.n ∧
      (∃ hnd : (List.range s).Nodup, IsBoundedReplacement m P (List.range s) hnd H) ∧
      hp ≤ hpNext ∧ hpNext ≤ hp + rmValOneSpace T_sub a P.size⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapped))) *
    (stPtr ↦ curN + (H.n - s)) * (stPtr + 1 ↦ (es ++ mapped).length) *
    (stPtr + 2 ↦ hpNext) * (stPtr + 3 ↦ max eMax H.n) *
    Assn.block hp (hpNext - hp) * Assn.free hpNext r

private lemma merge_valOne_scratch {hp pcLen s hpRec outPtr hEncLen hpNext : ℕ}
    {P_enc X H_enc : List ℕ}
    (hP : P_enc.length = pcLen) (hX : X.length = s) (hH : H_enc.length = hEncLen)
    (hrec : hpRec = hp + pcLen + s)
    (hlo : hpRec + 2 ≤ outPtr) (hhi : outPtr + hEncLen ≤ hpNext) :
    Assn.list hp P_enc * Assn.list (hp + pcLen) X *
      (hpRec ↦ outPtr) * (hpRec + 1 ↦ hEncLen) *
      Assn.block (hpRec + 2) (outPtr - (hpRec + 2)) * Assn.list outPtr H_enc *
      Assn.block (outPtr + hEncLen) (hpNext - (outPtr + hEncLen)) ≤
      Assn.block hp (hpNext - hp) := by
  have hhdr : (hpRec ↦ outPtr) * (hpRec + 1 ↦ hEncLen) *
      Assn.block (hpRec + 2) (outPtr - (hpRec + 2)) * Assn.list outPtr H_enc *
      Assn.block (outPtr + hEncLen) (hpNext - (outPtr + hEncLen)) ≤
      Assn.block hpRec (hpNext - hpRec) := by
    simpa only [hH] using headerOut_le_block (a := hpRec) (outPtr := outPtr) (v := hpNext)
      (xs := H_enc) hlo (by wr_omega)
  calc _ = Assn.list hp P_enc * Assn.list (hp + pcLen) X *
            ((hpRec ↦ outPtr) * (hpRec + 1 ↦ hEncLen) *
              Assn.block (hpRec + 2) (outPtr - (hpRec + 2)) * Assn.list outPtr H_enc *
              Assn.block (outPtr + hEncLen) (hpNext - (outPtr + hEncLen))) := by ac_rfl
    _ ≤ Assn.block hp pcLen * Assn.block (hp + pcLen) s * Assn.block hpRec (hpNext - hpRec) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hP) (Assn.list_le_block hX)) hhdr
    _ = Assn.block hp (hpNext - hp) := by
          rw [block_merge_eq rfl, block_merge_eq (by wr_omega)]
          exact congrArg (Assn.block hp) (by wr_omega)

theorem rmValOne_meets {w a : ℕ} {m : ℕ → ℕ} {T_val : ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {f buildPcP recValP emitRepP updMaxP : ℕ}
    (hproc : prog.procs[f]? = some (rmValOneProg buildPcP recValP emitRepP updMaxP))
    (hbuildPc : Meets w prog buildPcP ((rmValBuildPieceSpec w).withCost fun x _ =>
      rmValBuildPieceCost (bucketPieceGraph x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.1)
        (x.2.2.2.2.1 x.2.2.2.2.2.2.1).length))
    (hrec : Meets w prog recValP ((rootedGraphSpec w m T_val).below (fun x _ => x.2.1.length) a))
    (hemitRep : Meets w prog emitRepP ((emitReplacementSpec w).withCost fun x _ => 110 * x.1.m + 30))
    (hupdMax : Meets w prog updMaxP ((updateMaxSpec w).withCost fun _ _ => 30)) :
    Meets w prog f ((rmValOneSpec w a m T_val).withCost fun x _ =>
      rmValOneCost (rmValSubBudget T_val a) (rmValMaxBound m a) a
        (bucketPieceGraph x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1).size) := by
  sep_enter ⟨G, R, numC, L, N, lid, embRList, c, es, cap, curN, hp, eMax, r⟩ with hpre
  wr_set M := rmValMaxBound m a
  wr_set T_sub := rmValSubBudget T_val a
  wr_set P := bucketPieceGraph G L N numC c
  wr_set s := (N c).length
  have hG : G.IsValid := hpre.1
  have hComp : Wram.IsCompOff G (R : Set ℕ) numC L N := hpre.2.1
  have hc : c < numC := hpre.2.2.1
  have hsa : s < a := hpre.2.2.2.1
  have hhpW : hp + rmValOneSpace T_sub a P.size + r < 2 ^ w := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP_enc : P.encode.length = 2 + 2 * P.m := graph_encode_length P
  have hP_sz : P.size = P.n + P.m := rfl
  have hpriv := bucketPieceGraph_priv_conn_and_adj hG hComp hc
  have hP_valid : P.IsValid := hpriv.1
  have hs_le_Pn : s ≤ P.n := hpriv.2.1
  have hT_le : T_val (s, 0) P.size ≤ T_sub P.size := le_rmValSubBudget hsa
  have hbpSp_eq : rmValBuildPieceSpace P s = P.encode.length + s := by
    unfold rmValBuildPieceSpace; wr_omega
  have hsp_le : P.encode.length + s + T_val (s, 0) P.size ≤ rmValOneSpace T_sub a P.size := by
    unfold rmValOneSpace; wr_omega
  wr_set padSp := rmValOneSpace T_sub a P.size - (P.encode.length + s + T_val (s, 0) P.size)
  have hsp_split : rmValOneSpace T_sub a P.size + r =
      rmValBuildPieceSpace P s + (T_val (s, 0) P.size + (padSp + r)) := by
    dsimp only [padSp]; wr_omega
  sep_step -- hp := mem[stPtr + 2]
  rw [hsp_split]
  sep_apply (free_split hp (rmValBuildPieceSpace P s) (T_val (s, 0) P.size + (padSp + r)))
  have hbpPre : RmValBuildPiecePre w G R numC L N lid c hp :=
    ⟨hG, hComp, hc, hpre.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.1,
     by have := hpre.2.2.2.2.2.2.2.2.2.2.1; dsimp only [s] at hsa; wr_omega,
     by change hp + rmValBuildPieceSpace P s < 2 ^ w; wr_omega, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  sep_step from (G, R, numC, L, N, lid, c, hp) -- hpRec := buildPcP(...)
  clear hbpPre
  have hhpRec_eq : hpRec = hp + P.encode.length + s := ‹hpRec = _›
  subst hhpRec_eq
  have hNoff_len : (offsets numC N).length = numC + 1 := length_offsets numC N
  have hNoff := offsets_getElem_start' numC N hc
  sep_apply (adj_eq noff nlist numC N).symm
  sep_step -- no0
  rw [hNoff.1] at hno0; subst hno0
  sep_step -- s
  rw [hNoff.2] at hs_1; simp only [Nat.add_sub_cancel_left] at hs_1; subst hs_1
  sep_step -- xPtr := hpRec - s
  have hxPtr_eq : xPtr = hp + P.encode.length := by wr_omega
  subst hxPtr_eq
  have hrange_len : (List.range s).length = s := List.length_range
  have hrange_nd : (List.range s).Nodup := List.nodup_range
  have hrange_lt : ∀ v ∈ List.range s, v < P.n := fun v hv =>
    lt_of_lt_of_le (List.mem_range.mp hv) hs_le_Pn
  sep_apply (show Assn.free (hp + rmValBuildPieceSpace P s) (T_val (s, 0) P.size + (padSp + r)) =
      Assn.free (hp + P.encode.length + s) (T_val ((List.range s).length, 0) P.size + (padSp + r)) by
    rw [hbpSp_eq, ← Nat.add_assoc, hrange_len])
  sep_step from (P, List.range s, padSp + r) -- hpNext := recValP(...)
  rw [hrange_len] at ‹hpNext ≤ _›
  obtain ⟨hnd_r, hH_rep⟩ := ‹∃ hnd : (List.range s).Nodup, IsBoundedReplacement m P (List.range s) hnd H›
  have hH_simp : H.IsSimple := hH_rep.1
  have hH_valid : H.IsValid := hH_simp.1
  have hH_ge : s ≤ H.n := by simpa only [hrange_len] using hH_rep.2.1
  have hH_le_m : H.n ≤ m s := by simpa only [hrange_len] using hH_rep.2.2.1
  have hH_le_M : H.n ≤ M := le_trans hH_le_m (le_rmValMaxBound hsa)
  have hH_m_le : H.m ≤ M * M :=
    le_trans (isSimple_m_le_sq hH_simp) (Nat.mul_le_mul hH_le_M hH_le_M)
  have hH_enc_pos : 0 < H.encode.length := by simp [Graph.encode]
  have hH_enc_2 : 2 ≤ H.encode.length := by rw [graph_encode_length]; wr_omega
  sep_step -- hPtr := mem[hpRec]
  sep_step -- hn := mem[hPtr]
  have hhn_eq : hn = H.n := by rw [‹hn = _›]; rfl
  subst hhn_eq
  sep_step -- curN := mem[stPtr]
  sep_step -- curM := mem[stPtr + 1]
  have hrem_aux : (∀ x ∈ N c, x < embRList.length) ∧ es.length + H.m ≤ cap ∧
      curN + H.n < 2 ^ w ∧ outPtr + 2 < 2 ^ w ∧ 2 < 2 ^ w ∧ eMax ≤ M ∧ M + 2 < 2 ^ w :=
    ⟨hpre.2.2.2.2.2.1,
     le_trans (Nat.add_le_add_left hH_m_le es.length) hpre.2.2.2.2.2.2.1,
     Nat.lt_of_le_of_lt (Nat.add_le_add_left hH_le_M curN) hpre.2.2.2.2.2.2.2.2.1,
     by wr_omega, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
     hpre.2.2.2.2.2.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  clear hpre
  rcases hrem_aux with ⟨hNemb, hcap_H, hcurN_H, hout2W, hw2, heMax_le, hMW⟩
  sep_step from (H, numC, N, embRList, c, es, cap, curN) -- newM := emitRepP(...)
  have hnm_eq : newM = (es ++ mapRepEdges N (fun x => embRList.getD x 0) c curN H).length := ‹newM = _›
  subst hnm_eq
  sep_apply adj_eq noff nlist numC N
  sep_step -- mem[stPtr] := curN + (hn - s)
  sep_step -- mem[stPtr + 1] := newM
  sep_step -- mem[stPtr + 2] := hpNext
  sep_step from (eMax, H.n) -- updMaxP(stPtr + 3, hn)
  sep_apply (show Assn.free hpNext (padSp + r) = Assn.free hpNext r * Assn.free (hpNext + r) padSp by
    rw [Nat.add_comm padSp r, free_split])
  sep_apply (free_le_gc (hpNext + r) padSp)
  sep_apply (merge_valOne_scratch (hp := hp) (pcLen := P.encode.length) (s := s)
    (hpRec := hp + P.encode.length + s) (outPtr := outPtr) (hEncLen := H.encode.length)
    (hpNext := hpNext) rfl hrange_len rfl rfl (by wr_omega) (by wr_omega))
  have hcr : (rmValBuildPieceCost P s : ℤ) + (T_val (s, 0) P.size : ℤ) +
      (110 * H.m + 30 : ℤ) + 30 + 200 ≤ (rmValOneCost T_sub M a P.size : ℤ) := by
    unfold rmValOneCost rmValBuildPieceCost
    have h1 : 110 * H.m ≤ 110 * (M * M) := Nat.mul_le_mul_left 110 hH_m_le
    push_cast; wr_omega
  refine SE.ret (EvalsTo.const (by wr_omega)) rfl rfl ?_
  simp only [Spec.withCost, Outcome.value]
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ e) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ noff) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ nlist) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ voff) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ vlist) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ eoff) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ elist) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ lidPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ embR) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ outE) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ stPtr) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ H) le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ lid') le_rfl)
  refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ hpNext) le_rfl)
  dsimp only
  have hhpNext_le : hpNext ≤ hp + rmValOneSpace T_sub a P.size := by wr_omega
  have hret_pure : [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] =
      [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, c] ∧
      (0 : ℕ) = 0 ∧ lid'.length = G.n ∧
      (∃ hnd : (List.range s).Nodup, IsBoundedReplacement m P (List.range s) hnd H) ∧
      hp ≤ hpNext ∧ hpNext ≤ hp + rmValOneSpace T_sub a P.size :=
    ⟨rfl, rfl, ‹lid'.length = G.n›, ⟨hnd_r, hH_rep⟩, by wr_omega, hhpNext_le⟩
  rw [pure_eq_one' hret_pure, one_mul]
  refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by simp only [Expr.size]; rw [hrange_len] at *; dsimp only [P, s, M, T_sub] at hcr ⊢; wr_omega)) le_rfl) ?_
  rw [mul_comm Assn.gc]
  apply Assn.mul_le_mul_of_le _ le_rfl
  simp only [List.prod_cons, List.prod_nil, mul_one]
  generalize Assn.list e (edgeCells G.edges) = _V0
  generalize Assn.adj noff nlist numC N = _V1
  generalize Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) = _V2
  generalize Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) = _V3
  generalize Assn.list lidPtr lid' = _V4
  generalize Assn.list embR embRList = _V5
  generalize Assn.list outE (Wram.padList (cap + cap) (edgeCells (es ++ mapRepEdges N (fun x => embRList.getD x 0) c curN H))) = _V6
  generalize (stPtr ↦ curN + (H.n - s)) = _V7
  generalize (stPtr + 1 ↦ (es ++ mapRepEdges N (fun x => embRList.getD x 0) c curN H).length) = _V8
  generalize (stPtr + 2 ↦ hpNext) = _V9
  generalize (stPtr + 3 ↦ max eMax H.n) = _V10
  generalize Assn.block hp (hpNext - hp) = _V11
  generalize Assn.free hpNext r = _V12
  exact le_of_eq (by ac_rfl)

/-! ## Section 4: `rmValLoopProg` and loop summation bounds -/

wram_def rmValLoopProg (oneP : ℕ)
    (e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, numC) {
  for c in 0 .. numC {
    d := oneP(e, noff, nlist, voff, vlist, eoff, elist, lid, embR, outE, stPtr, c)
    d := 0
  }
  return 0
}

def RmValLoopPre (w a : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ)
    (G C_R : Graph) (R : Finset ℕ) (numC : ℕ) (L : List ℕ) (N : ℕ → List ℕ)
    (lid embRList : List ℕ) (cap hp0 r : ℕ) : Prop :=
  let M := rmValMaxBound m a
  let T_sub := rmValSubBudget T_val a
  let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
  G.IsValid ∧ C_R.n ≤ G.n ∧ C_R.m ≤ G.m ∧
  Wram.IsCompOff G (R : Set ℕ) numC L N ∧
  (∀ c < numC, (N c).length < a) ∧
  lid.length = G.n ∧ (∀ c < numC, ∀ x ∈ N c, x < embRList.length) ∧
  G.m + numC * (M * M) ≤ cap ∧ cap + 2 < 2 ^ w ∧
  G.n + numC * M + M < 2 ^ w ∧ G.n + 2 < 2 ^ w ∧ a + 2 < 2 ^ w ∧ M + 2 < 2 ^ w ∧
  hp0 + sp0 + r < 2 ^ w ∧ 2 < 2 ^ w

def rmValLoopSpec (w a : ℕ) (m : ℕ → ℕ) (T_val : ℕ × ℕ → ℕ → ℕ) :
    Spec (Graph × Graph × Finset ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (G, C_R, R, numC, L, N, lid, embRList, cap, hp0, r) args =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ),
    let M := rmValMaxBound m a
    let T_sub := rmValSubBudget T_val a
    let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
    let ct0 := rmValLoopRemCost T_sub M a G L N numC 0
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, numC] ∧
      RmValLoopPre w a m T_val G C_R R numC L N lid embRList cap hp0 r⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells C_R.edges)) *
    (stPtr ↦ C_R.n) * (stPtr + 1 ↦ C_R.m) * (stPtr + 2 ↦ hp0) * (stPtr + 3 ↦ 0) *
    Assn.free hp0 (sp0 + r) * $ ((ct0 + 35 * numC + 25 : ℕ) : ℤ)
  post := fun (G, C_R, _R, numC, L, N, _lid, embRList, cap, hp0, r) args res =>
    ⨆ (e : ℕ) (noff : ℕ) (nlist : ℕ) (voff : ℕ) (vlist : ℕ) (eoff : ℕ) (elist : ℕ)
      (lidPtr : ℕ) (embR : ℕ) (outE : ℕ) (stPtr : ℕ)
      (H_rep : ℕ → Graph) (lid' : List ℕ) (hpEnd : ℕ) (eMax : ℕ),
    let M := rmValMaxBound m a
    let T_sub := rmValSubBudget T_val a
    let sp0 := rmValLoopRemSpace T_sub a G L N numC 0
    let embRfn := fun x => embRList.getD x 0
    let J := compactGraph C_R numC N embRfn H_rep
    ⌜args = [e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, numC] ∧ res = 0 ∧
      lid'.length = G.n ∧
      (∀ c < numC, ∃ hnd : (List.range (N c).length).Nodup,
        IsBoundedReplacement m (bucketPieceGraph G L N numC c) (List.range (N c).length) hnd (H_rep c)) ∧
      (∀ c < numC, (H_rep c).n ≤ eMax) ∧ eMax ≤ M ∧
      hp0 ≤ hpEnd ∧ hpEnd ≤ hp0 + sp0⌝ *
    Assn.list e (edgeCells G.edges) *
    Assn.adj noff nlist numC N *
    Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)) *
    Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)) *
    Assn.list lidPtr lid' * Assn.list embR embRList *
    Assn.list outE (Wram.padList (cap + cap) (edgeCells J.edges)) *
    (stPtr ↦ J.n) * (stPtr + 1 ↦ J.m) * (stPtr + 2 ↦ hpEnd) * (stPtr + 3 ↦ eMax) *
    Assn.block hp0 (hpEnd - hp0) * Assn.free hpEnd r

private lemma privOff_congr_lt' {H₁ H₂ : ℕ → Graph} {N : ℕ → List ℕ} {base c : ℕ}
    (h : ∀ i < c, H₁ i = H₂ i) : privOff H₁ N base c = privOff H₂ N base c := by
  induction c with
  | zero => rfl
  | succ k ih => simp only [privOff, ih (fun i hi => h i (by wr_omega)), h k (by wr_omega)]

private lemma compactEdgesPrefix_congr_lt' {C_R : Graph} {N : ℕ → List ℕ} {embR : ℕ → ℕ}
    {H₁ H₂ : ℕ → Graph} {c : ℕ} (h : ∀ i < c, H₁ i = H₂ i) :
    compactEdgesPrefix C_R N embR H₁ c = compactEdgesPrefix C_R N embR H₂ c := by
  unfold compactEdgesPrefix; congr 1
  refine List.flatMap_congr fun i hi => ?_
  have hic : i < c := List.mem_range.mp hi
  rw [privOff_congr_lt' (fun j hj => h j (lt_trans hj hic)), h i hic]

theorem rmValLoop_meets {w a : ℕ} {m : ℕ → ℕ} {T_val : ℕ × ℕ → ℕ → ℕ}
    {prog : Program} {f oneP : ℕ}
    (hproc : prog.procs[f]? = some (rmValLoopProg oneP))
    (hone : Meets w prog oneP ((rmValOneSpec w a m T_val).withCost fun x _ =>
      rmValOneCost (rmValSubBudget T_val a) (rmValMaxBound m a) a
        (bucketPieceGraph x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1).size)) :
    Meets w prog f (rmValLoopSpec w a m T_val) := by
  sep_enter ⟨G, C_R, R, numC, L, N, lid, embRList, cap, hp0, r⟩ with hpre
  rcases hpre with ⟨hG, hCRn, hCRm, hComp, hNlt_a, hlid_len, hNlt_emb,
    hcap, hcapW, hGnM_W, hGnW, haW, hMW, hhp0W, hw2⟩
  wr_set M := rmValMaxBound m a
  wr_set T_sub := rmValSubBudget T_val a
  wr_set embRfn := fun x => embRList.getD x 0
  wr_set sp0 := rmValLoopRemSpace T_sub a G L N numC 0
  have h0_edge : C_R.edges = compactEdgesPrefix C_R N embRfn (fun _ => Graph.mk 0 []) 0 :=
    (compactEdgesPrefix_zero C_R N embRfn _).symm
  have h0_n : C_R.n = privOff (fun _ => Graph.mk 0 []) N C_R.n 0 := rfl
  have h0_m : C_R.m = (compactEdgesPrefix C_R N embRfn (fun _ => Graph.mk 0 []) 0).length := by
    simp [compactEdgesPrefix_zero, Graph.m]
  sep_apply (congrArg (fun es => Assn.list outE (Wram.padList (cap + cap) (edgeCells es))) h0_edge)
  sep_apply (congrArg (fun n => stPtr ↦ n) h0_n)
  sep_apply (congrArg (fun m => stPtr + 1 ↦ m) h0_m)
  sep_apply (show Assn.free hp0 (sp0 + r) = Assn.block hp0 (hp0 - hp0) * Assn.free hp0 (sp0 + r) by simp)
  sep_for (fun c (st : (ℕ → Graph) × List ℕ × ℕ × ℕ) =>
    ⟨[e, noff, nlist, voff, vlist, eoff, elist, lidPtr, embR, outE, stPtr, numC, c, 0],
      c ≤ numC ∧ st.2.1.length = G.n ∧ hp0 ≤ st.2.2.1 ∧
        st.2.2.1 + rmValLoopRemSpace T_sub a G L N numC c ≤ hp0 + sp0 ∧
        (∀ i < c, ∃ hnd : (List.range (N i).length).Nodup,
          IsBoundedReplacement m (bucketPieceGraph G L N numC i) (List.range (N i).length) hnd (st.1 i)) ∧
        (∀ i < c, (st.1 i).n ≤ st.2.2.2) ∧ st.2.2.2 ≤ M,
      rmValLoopRemCost T_sub M a G L N numC c + 20 * (numC - c) + 5,
      [Assn.list e (edgeCells G.edges),
       Assn.adj noff nlist numC N,
       Assn.adj voff vlist (numC + 1) (adjOf (vertPairs L G.n numC)),
       Assn.adj eoff elist (numC + 1) (adjOf (edgePairs G L numC)),
       Assn.list lidPtr st.2.1,
       Assn.list embR embRList,
       Assn.list outE (Wram.padList (cap + cap) (edgeCells (compactEdgesPrefix C_R N embRfn st.1 c))),
       stPtr ↦ privOff st.1 N C_R.n c,
       stPtr + 1 ↦ (compactEdgesPrefix C_R N embRfn st.1 c).length,
       stPtr + 2 ↦ st.2.2.1,
       stPtr + 3 ↦ st.2.2.2,
       Assn.block hp0 (st.2.2.1 - hp0),
       Assn.free st.2.2.1 (rmValLoopRemSpace T_sub a G L N numC c + r)]⟩)
    with ⟨H_rep, lidCur, hpCur, eMaxCur⟩
  · have hsp_succ := rmValLoopRemSpace_succ T_sub a G L N hhi
    have hct_succ := rmValLoopRemCost_succ T_sub M a G L N hhi
    have hH_le_M_lt : ∀ i < c, (H_rep i).IsSimple ∧ (H_rep i).n ≤ M := fun i hi => by
      obtain ⟨_, hrep⟩ := hinv_4 i hi
      refine ⟨hrep.1, le_trans ?_ (le_rmValMaxBound (hNlt_a i (by wr_omega)))⟩
      simpa only [List.length_range] using hrep.2.2.1
    have hcurN_le : privOff H_rep N C_R.n c + M < 2 ^ w := by
      have h1 := privOff_le_add_mul (H_rep := H_rep) (N := N) (base := C_R.n) (M := M) (c := c)
        (fun i hi => (hH_le_M_lt i hi).2)
      have h2 : (c + 1) * M ≤ numC * M := Nat.mul_le_mul_right M hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hcurM_le : (compactEdgesPrefix C_R N embRfn H_rep c).length + M * M ≤ cap := by
      have h1 := compactEdgesPrefix_length_le (C_R := C_R) (N := N) (embR := embRfn) (H_rep := H_rep)
        (M := M) (c := c) hH_le_M_lt
      have h2 : (c + 1) * (M * M) ≤ numC * (M * M) := Nat.mul_le_mul_right (M * M) hhi
      rw [Nat.add_mul, one_mul] at h2; wr_omega
    have hsp_assoc : rmValLoopRemSpace T_sub a G L N numC c + r =
        rmValOneSpace T_sub a (bucketPieceGraph G L N numC c).size +
          (rmValLoopRemSpace T_sub a G L N numC (c + 1) + r) := by wr_omega
    sep_apply (congrArg (Assn.free hpCur) hsp_assoc)
    have honePre : RmValOnePre w a m T_val G R numC L N lidCur embRList c
        (compactEdgesPrefix C_R N embRfn H_rep c) cap (privOff H_rep N C_R.n c) hpCur eMaxCur
        (rmValLoopRemSpace T_sub a G L N numC (c + 1) + r) :=
      ⟨hG, hComp, hhi, hNlt_a c hhi, hinv_1, hNlt_emb c hhi, hcurM_le, hcapW,
       hcurN_le, hGnW, haW, hinv_6, hMW, by dsimp only [T_sub, sp0] at hsp_succ hinv_3 hhp0W ⊢; wr_omega, hw2⟩
    sep_step from (G, R, numC, L, N, lidCur, embRList, c,
        compactEdgesPrefix C_R N embRfn H_rep c, cap, privOff H_rep N C_R.n c, hpCur, eMaxCur,
        rmValLoopRemSpace T_sub a G L N numC (c + 1) + r)
      with hlidNext hRep_c hhpNext_lo hhpNext_hi -- d := oneP(...)
    clear honePre
    let H_next : ℕ → Graph := fun i => if i = c then H else H_rep i
    have hcongr_lt : ∀ i < c, H_next i = H_rep i := fun i hi => by simp [H_next, Nat.ne_of_lt hi]
    have hpriv_succ : privOff H_rep N C_R.n c + (H.n - (N c).length) =
        privOff H_next N C_R.n (c + 1) := by
      simp only [privOff, privOff_congr_lt' hcongr_lt, H_next, ↓reduceIte]
    have hedge_succ : compactEdgesPrefix C_R N embRfn H_rep c ++
        mapRepEdges N embRfn c (privOff H_rep N C_R.n c) H =
        compactEdgesPrefix C_R N embRfn H_next (c + 1) := by
      rw [compactEdgesPrefix_succ, compactEdgesPrefix_congr_lt' hcongr_lt,
          privOff_congr_lt' hcongr_lt]
      simp [H_next]
    have hblk_merge : Assn.block hp0 (hpCur - hp0) * Assn.block hpCur (hpNext - hpCur) =
        Assn.block hp0 (hpNext - hp0) := by
      rw [block_merge_eq (by wr_omega)]
      exact congrArg (Assn.block hp0) (by wr_omega)
    have hRep_next : ∀ i < c + 1, ∃ hnd : (List.range (N i).length).Nodup,
        IsBoundedReplacement m (bucketPieceGraph G L N numC i) (List.range (N i).length) hnd (H_next i) := by
      intro i hi
      by_cases hic : i < c
      · simp only [H_next, Nat.ne_of_lt hic, ↓reduceIte]; exact hinv_4 i hic
      · have hEq : i = c := by wr_omega
        subst hEq; simp only [H_next, ↓reduceIte]; exact hRep_c
    have hH_le_M_c : H.n ≤ M := by
      obtain ⟨_, hr⟩ := hRep_c
      exact le_trans (by simpa only [List.length_range] using hr.2.2.1) (le_rmValMaxBound (hNlt_a c hhi))
    have heMax_next : (∀ i < c + 1, (H_next i).n ≤ max eMaxCur H.n) ∧ max eMaxCur H.n ≤ M := by
      refine ⟨fun i hi => ?_, by wr_omega⟩
      by_cases hic : i < c
      · simp only [H_next, Nat.ne_of_lt hic, ↓reduceIte]; exact le_trans (hinv_5 i hic) (Nat.le_max_left _ _)
      · have hEq : i = c := by wr_omega
        subst hEq; simp only [H_next, ↓reduceIte]; exact Nat.le_max_right _ _
    have heMax_next_1 := heMax_next.1
    have heMax_next_2 := heMax_next.2
    sep_apply (congrArg (fun n => stPtr ↦ n) hpriv_succ)
    sep_apply (congrArg (fun es => Assn.list outE (Wram.padList (cap + cap) (edgeCells es))) hedge_succ)
    sep_apply (congrArg (fun es => stPtr + 1 ↦ es.length) hedge_succ)
    sep_apply hblk_merge
    sep_step -- d := 0
    all_goals (dsimp only [T_sub, M] at *; wr_omega)
  · rw [rmValLoopRemSpace_end, Nat.add_zero] at hinv_3
    rw [rmValLoopRemSpace_end, Nat.zero_add, rmValLoopRemCost_end]
    sep_apply (show (stPtr ↦ privOff H_rep N C_R.n numC) =
      (stPtr ↦ (compactGraph C_R numC N embRfn H_rep).n) from rfl)
    sep_apply (show (stPtr + 1 ↦ (compactEdgesPrefix C_R N embRfn H_rep numC).length) =
      (stPtr + 1 ↦ (compactGraph C_R numC N embRfn H_rep).m) from rfl)
    sep_step -- return 0

/-! ## Section 5: Summation bounds and linkable module -/

private lemma rmValLoopRemSpace_zero_eq (T_sub : ℕ → ℕ) (a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC : ℕ) :
    rmValLoopRemSpace T_sub a G L N numC 0 =
      ((List.range numC).map fun i => rmValOneSpace T_sub a (bucketPieceGraph G L N numC i).size).sum := by
  unfold rmValLoopRemSpace
  simp only [List.drop_zero]
  induction List.range numC with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma rmValLoopRemCost_zero_eq (T_sub : ℕ → ℕ) (M a : ℕ) (G : Graph) (L : List ℕ)
    (N : ℕ → List ℕ) (numC : ℕ) :
    rmValLoopRemCost T_sub M a G L N numC 0 =
      ((List.range numC).map fun i => rmValOneCost T_sub M a (bucketPieceGraph G L N numC i).size).sum := by
  unfold rmValLoopRemCost
  simp only [List.drop_zero]
  induction List.range numC with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem rmValLoopRemSpace_zero_le {T_sub : ℕ → ℕ} {a : ℕ} (ha : 1 ≤ a)
    {G : Graph} {R : Set ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G R numC L N) (hNlt : ∀ c < numC, (N c).length < a) :
    rmValLoopRemSpace T_sub a G L N numC 0 ≤
      ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum +
        (3 * a + 2) * G.size := by
  rw [rmValLoopRemSpace_zero_eq]
  have hsum_sz : ((List.range numC).map fun i => (bucketPieceGraph G L N numC i).size).sum ≤
      a * G.size := sum_piece_sizes_le hComp ha hNlt
  have hnumC_le : numC ≤ G.size := le_trans hComp.2.1 (Nat.le_add_right G.n G.m)
  have hlin : ∀ l : List ℕ,
      (l.map fun i => rmValOneSpace T_sub a (bucketPieceGraph G L N numC i).size).sum =
      (l.map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum +
      2 * (l.map fun i => (bucketPieceGraph G L N numC i).size).sum + (2 + a) * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]; unfold rmValOneSpace; ring
  rw [hlin, List.length_range]
  have hmul : (2 + a) * numC ≤ (2 + a) * G.size := Nat.mul_le_mul_left _ hnumC_le
  have hmul2 : 2 * (a * G.size) + (2 + a) * G.size = (3 * a + 2) * G.size := by ring
  wr_omega

theorem rmValLoopRemCost_zero_le {T_sub : ℕ → ℕ} {M a : ℕ} (ha : 1 ≤ a)
    {G : Graph} {R : Set ℕ} {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff G R numC L N) (hNlt : ∀ c < numC, (N c).length < a) :
    rmValLoopRemCost T_sub M a G L N numC 0 ≤
      ((List.range numC).map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum +
        (110 * (M * M) + 140 * a + 480) * G.size := by
  rw [rmValLoopRemCost_zero_eq]
  have hsum_sz : ((List.range numC).map fun i => (bucketPieceGraph G L N numC i).size).sum ≤
      a * G.size := sum_piece_sizes_le hComp ha hNlt
  have hnumC_le : numC ≤ G.size := le_trans hComp.2.1 (Nat.le_add_right G.n G.m)
  have hlin : ∀ l : List ℕ,
      (l.map fun i => rmValOneCost T_sub M a (bucketPieceGraph G L N numC i).size).sum =
      (l.map fun i => T_sub (bucketPieceGraph G L N numC i).size).sum +
      110 * (l.map fun i => (bucketPieceGraph G L N numC i).size).sum +
      (110 * (M * M) + 30 * a + 480) * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]; unfold rmValOneCost; ring
  rw [hlin, List.length_range]
  have hmul : (110 * (M * M) + 30 * a + 480) * numC ≤ (110 * (M * M) + 30 * a + 480) * G.size :=
    Nat.mul_le_mul_left _ hnumC_le
  have hmul2 : 110 * (a * G.size) + (110 * (M * M) + 30 * a + 480) * G.size =
      (110 * (M * M) + 140 * a + 480) * G.size := by ring
  wr_omega

/-- Deterministic linkable module for the value-mode component loop. -/
def rmCompValMod (recValName : String) : Module String := ⟨[
  ("rm_fillRange", fun _ => fillRangeProg),
  ("rm_updateMax", fun _ => updateMaxProg),
  ("rm_valBuildPiece", fun idx => rmValBuildPieceProg
    (idx "writeLocalIds") (idx "emitPieceGraph") (idx "rm_fillRange")),
  ("rm_valOne", fun idx => rmValOneProg
    (idx "rm_valBuildPiece") (idx recValName) (idx "emitReplacement") (idx "rm_updateMax")),
  ("rm_valLoop", fun idx => rmValLoopProg (idx "rm_valOne"))
]⟩

theorem rmCompValMod_noRand (recValName : String) :
    (rmCompValMod recValName).NoRand := by
  unfold rmCompValMod; wram_no_rand

end MinorDecomp
