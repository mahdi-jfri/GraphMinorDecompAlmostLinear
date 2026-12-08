module

public import MinorDecomp.Dyn.WramTDDecodeBags
public import WordRAM.Std.Bfs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Tree Decomposition Edge Duplication & Binarization (`tdDecodeTreeMod`)

Converts the `encPairs D.treeEdges` suffix of `TreeDecomp.encode D` (paired with `WordRAM.Std.adjBuild`
and `WordRAM.Std.bfs`) into flat binary rooted tree arrays `(cPar, cLeft, cRight, topBL, topBag)`
on `mBin ≤ 2 * K` nodes in `O(K · (B0 + 1) + 1)` time, ready for `rcShallowLoop`
(`WramShallowDriver.lean`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

section DecodeTreeMath

/-- Duplicate each undirected edge `(u, v)` into directed edges `(u, v)` and `(v, u)`. -/
def dupPairs (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.flatMap fun e => [(e.1, e.2), (e.2, e.1)]

lemma dupPairs_length (es : List (ℕ × ℕ)) : (dupPairs es).length = 2 * es.length := by
  induction es with
  | nil => simp [dupPairs]
  | cons e tl ih =>
    simp only [dupPairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    wr_omega

lemma dupPairs_append (es fs : List (ℕ × ℕ)) :
    dupPairs (es ++ fs) = dupPairs es ++ dupPairs fs := by
  simp [dupPairs]

lemma edgeCells_dupPairs_length (es : List (ℕ × ℕ)) :
    (edgeCells (dupPairs es)).length = 4 * es.length := by
  have h1 : ∀ ps : List (ℕ × ℕ), (edgeCells ps).length = 2 * ps.length := by
    intro ps; induction ps with
    | nil => simp [edgeCells]
    | cons p tl ih => simp [edgeCells] at ih ⊢; wr_omega
  rw [h1, dupPairs_length]; wr_omega

lemma mem_adjOf_dupPairs_iff (es : List (ℕ × ℕ)) (u v : ℕ) :
    v ∈ adjOf (dupPairs es) u ↔ ∃ e ∈ es, Joins e u v := by
  unfold adjOf dupPairs Joins
  simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨⟨e, he, rfl | rfl⟩, hpu⟩, rfl⟩
    · exact ⟨e, he, Or.inl ⟨hpu, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, hpu⟩⟩
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨(e.1, e.2), ⟨⟨e, he, Or.inl rfl⟩, h1⟩, h2⟩
    · exact ⟨(e.2, e.1), ⟨⟨e, he, Or.inr rfl⟩, h2⟩, h1⟩

/-- Children of node `u` in the BFS-rooted tree (`dist[u] < dist[v]`). -/
def treeChildren (G : ℕ → List ℕ) (dist : List ℕ) (u : ℕ) : List ℕ :=
  (G u).filter fun v => decide (dist.getD u 0 < dist.getD v 0)

/-- State of the flat binary TD arrays during binarization of `0 .. K - 1`. -/
structure BinTreeState where
  topBL : List ℕ
  topBag : List ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ
  nextId : ℕ

/-- Pure step model of attaching one child `v` while binarizing node `u` with remaining count `rem`. -/
def binAttachOne (u mCap B0 v rem cur : ℕ) (st : BinTreeState) : ℕ × BinTreeState :=
  if st.cLeft.getD cur mCap = mCap then
    (cur, { st with
      cLeft := st.cLeft.set cur v
      cPar := st.cPar.set v cur })
  else if rem = 1 then
    (cur, { st with
      cRight := st.cRight.set cur v
      cPar := st.cPar.set v cur })
  else
    let z := st.nextId
    (z, {
      topBL := st.topBL.set z (st.topBL.getD u 0)
      topBag := flatSetRow st.topBag B0 z (flatRow st.topBag B0 u)
      cPar := (st.cPar.set z cur).set v z
      cLeft := st.cLeft.set z v
      cRight := st.cRight.set cur z
      nextId := z + 1 })

/-- Pure fold model of binarizing node `u` across the first `k` neighbors of `G u`. -/
def binNodeFold (G : ℕ → List ℕ) (dist : List ℕ) (u mCap B0 : ℕ) :
    ℕ → ℕ → ℕ → BinTreeState → ℕ × ℕ × BinTreeState
  | 0, rem, cur, st => (rem, cur, st)
  | k + 1, rem, cur, st =>
    let (rem', cur', st') := binNodeFold G dist u mCap B0 k rem cur st
    let v := (G u).getD k 0
    if dist.getD u 0 < dist.getD v 0 then
      let (cur'', st'') := binAttachOne u mCap B0 v rem' cur' st'
      (rem' - 1, cur'', st'')
    else
      (rem', cur', st')

/-- Pure model of binarizing node `u` completely. -/
def binNodeModel (G : ℕ → List ℕ) (dist : List ℕ) (u mCap B0 : ℕ) (st : BinTreeState) : BinTreeState :=
  (binNodeFold G dist u mCap B0 (G u).length (treeChildren G dist u).length u st).2.2

/-- Pure model of binarizing nodes `0 .. k - 1`. -/
def binTreeModel (G : ℕ → List ℕ) (dist : List ℕ) (mCap B0 : ℕ) (st0 : BinTreeState) : ℕ → BinTreeState
  | 0 => st0
  | k + 1 => binNodeModel G dist k mCap B0 (binTreeModel G dist mCap B0 st0 k)

lemma binAttachOne_lengths {u mCap B0 v rem cur : ℕ} {st : BinTreeState}
    (hbl : st.topBL.length = mCap) (hbag : st.topBag.length = mCap * B0)
    (hp : st.cPar.length = mCap) (hl : st.cLeft.length = mCap) (hr : st.cRight.length = mCap)
    (hu : u < mCap) (hz : st.nextId < mCap) :
    let res := binAttachOne u mCap B0 v rem cur st
    res.2.topBL.length = mCap ∧ res.2.topBag.length = mCap * B0 ∧
    res.2.cPar.length = mCap ∧ res.2.cLeft.length = mCap ∧ res.2.cRight.length = mCap ∧
    res.2.nextId ≤ st.nextId + 1 := by
  unfold binAttachOne
  split_ifs
  · exact ⟨hbl, hbag, by simp [hp], by simp [hl], hr, by dsimp only; wr_omega⟩
  · exact ⟨hbl, hbag, by simp [hp], hl, by simp [hr], by dsimp only; wr_omega⟩
  · have hrow_len : (flatRow st.topBag B0 u).length = B0 := by
      unfold flatRow; rw [List.length_take, List.length_drop, hbag]
      have : (u + 1) * B0 ≤ mCap * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
      have : u * B0 + B0 = (u + 1) * B0 := by ring
      wr_omega
    exact ⟨by simp [hbl], flatSetRow_length hbag hrow_len hz, by simp [hp], by simp [hl], by simp [hr], le_rfl⟩

end DecodeTreeMath

/-! ## Verified Word-RAM Tree Decoding & Binarization (`tdDecodeTreeMod`) -/

section WramDecodeTree

private lemma block_four_pop_dt (p cap : ℕ) (h : 4 ≤ cap) :
    Assn.block p cap =
      (⨆ a : ℕ, ⨆ b : ℕ, ⨆ c : ℕ, ⨆ d : ℕ, Assn.list p [a, b, c, d]) *
      Assn.block (p + 4) (cap - 4) := by
  have hc : cap = 4 + (cap - 4) := by wr_omega
  conv_lhs => rw [hc, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 4
    · rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hl
      simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul]
      exact le_trans (le_iSup (fun d' => Assn.list p [a, b, c, d']) d)
        (le_trans (le_iSup (fun c' => ⨆ d', Assn.list p [a, b, c', d']) c)
          (le_trans (le_iSup (fun b' => ⨆ c', ⨆ d', Assn.list p [a, b', c', d']) b)
            (le_iSup (fun a' => ⨆ b', ⨆ c', ⨆ d', Assn.list p [a', b', c', d']) a)))
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b; rw [iSup_le_iff]; intro c; rw [iSup_le_iff]; intro d
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 4⌝ * Assn.list p l) [a, b, c, d])

/-- Duplicates `encPairs es` at `pEdgesEnc` into directed `edgeCells (dupPairs es)` at `pOut`,
returning `2 * es.length` (`O(es.length + 1)`). -/
wram_def tdDupEdges (pEdgesEnc, pOut) {
  E := mem[pEdgesEnc]
  i := 0
  while i < E {
    u := mem[pEdgesEnc + 1 + 2 * i]
    v := mem[pEdgesEnc + 2 + 2 * i]
    off := 4 * i
    mem[pOut + off] := u
    mem[pOut + off + 1] := v
    mem[pOut + off + 2] := v
    mem[pOut + off + 3] := u
    i := i + 1
  }
  return 2 * E
}

def tdDupEdgesSpec (ws : ℕ) : Spec (List (ℕ × ℕ)) where
  pre := fun es args =>
    ⨆ (pEdgesEnc : ℕ) (pOut : ℕ),
      ⌜args = [pEdgesEnc, pOut] ∧
        pEdgesEnc + 1 + 2 * es.length < 2 ^ ws ∧
        pOut + 4 * es.length < 2 ^ ws ∧
        4 * es.length + 32 < 2 ^ ws⌝ *
      Assn.list pEdgesEnc (encPairs es) * Assn.block pOut (4 * es.length)
  post := fun es args mDir =>
    ⨆ (pEdgesEnc : ℕ) (pOut : ℕ),
      ⌜args = [pEdgesEnc, pOut] ∧ mDir = 2 * es.length⌝ *
      Assn.list pEdgesEnc (encPairs es) * Assn.list pOut (edgeCells (dupPairs es))

set_option maxHeartbeats 800000 in
theorem tdDupEdges_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdDupEdges) :
    Meets ws prog f ((tdDupEdgesSpec ws).withCost fun es _ => 90 * es.length + 40) := by
  sep_enter es with hpE_ws hpO_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h2_ws : 2 < 2 ^ ws := by wr_omega
  have h3_ws : 3 < 2 ^ ws := by wr_omega
  have h4_ws : 4 < 2 ^ ws := by wr_omega
  have he_len : (encPairs es).length = 1 + 2 * es.length := by
    unfold encPairs; simp only [List.length_cons]
    have : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
      intro ps; induction ps with
      | nil => simp
      | cons p tl ih => simp [ih]; wr_omega
    rw [this]; wr_omega
  have he_0 : (encPairs es)[0]'(by wr_omega) = es.length := rfl
  sep_step -- E := mem[pEdgesEnc]
  subst hE; rw [he_0]
  sep_step -- i := 0
  sep_apply (show Assn.block pOut (4 * es.length) =
      Assn.list pOut (edgeCells (dupPairs (es.take 0))) *
      Assn.block (pOut + 4 * 0) (4 * (es.length - 0)) by simp [dupPairs, edgeCells])
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[pEdgesEnc, pOut, es.length, st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ es.length,
      90 * (es.length - st.1) + 15,
      [Assn.list pEdgesEnc (encPairs es),
       Assn.list pOut (edgeCells (dupPairs (es.take st.1))),
       Assn.block (pOut + 4 * st.1) (4 * (es.length - st.1))]⟩ : SInv))
    (fun st => es.length - st.1)
    from (0, 0, 0, 0)
    with ⟨i, u0, v0, off0⟩
  · have hi_lt : i < es.length := hcond
    have hget_pair : ∀ (ps : List (ℕ × ℕ)) (j : ℕ) (hj : j < ps.length),
        (encPairs ps)[1 + 2 * j]'(by
          unfold encPairs; simp only [List.length_cons]
          have hfl : ∀ qs : List (ℕ × ℕ), (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            intro qs; induction qs with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
          rw [hfl]; wr_omega) = (ps[j]'hj).1 ∧
        (encPairs ps)[2 + 2 * j]'(by
          unfold encPairs; simp only [List.length_cons]
          have hfl : ∀ qs : List (ℕ × ℕ), (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            intro qs; induction qs with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
          rw [hfl]; wr_omega) = (ps[j]'hj).2 := by
      have hfl_get : ∀ (ps : List (ℕ × ℕ)) (j : ℕ) (hj : j < ps.length),
          (ps.flatMap fun p => [p.1, p.2])[2 * j]'(by
            have hfl : ∀ qs : List (ℕ × ℕ), (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
              intro qs; induction qs with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
            rw [hfl]; wr_omega) = (ps[j]'hj).1 ∧
          (ps.flatMap fun p => [p.1, p.2])[2 * j + 1]'(by
            have hfl : ∀ qs : List (ℕ × ℕ), (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
              intro qs; induction qs with | nil => simp | cons _ _ ih => simp [ih]; wr_omega
            rw [hfl]; wr_omega) = (ps[j]'hj).2 := by
        intro ps; induction ps with
        | nil => intro j hj; simp at hj
        | cons p tl ih =>
          intro j hj; cases j with
          | zero => simp
          | succ j' =>
            have h1 := ih j' (by simp at hj; wr_omega)
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (j' + 1) = (2 * j') + 2 by wr_omega,
              show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by wr_omega, List.getElem_cons_succ]
            exact h1
      intro ps j hj
      unfold encPairs
      simp only [show 1 + 2 * j = (2 * j) + 1 by wr_omega, show 2 + 2 * j = (2 * j + 1) + 1 by wr_omega,
        List.getElem_cons_succ]
      exact hfl_get ps j hj
    have h2i_ws : 2 * i < 2 ^ ws := by wr_omega
    have h4i_ws : 4 * i < 2 ^ ws := by wr_omega
    have hpE_1 : pEdgesEnc + 1 + 2 * i < 2 ^ ws := by wr_omega
    have hpE_2 : pEdgesEnc + 2 + 2 * i < 2 ^ ws := by wr_omega
    have hpO_0 : pOut + 4 * i < 2 ^ ws := by wr_omega
    have hpO_1 : pOut + 4 * i + 1 < 2 ^ ws := by wr_omega
    have hpO_2 : pOut + 4 * i + 2 < 2 ^ ws := by wr_omega
    have hpO_3 : pOut + 4 * i + 3 < 2 ^ ws := by wr_omega
    sep_step -- u := mem[pEdgesEnc + 1 + 2 * i]
    subst hu
    sep_step -- v := mem[pEdgesEnc + 2 + 2 * i]
    subst hv
    sep_step -- off := 4 * i
    sep_apply (block_four_pop_dt (pOut + 4 * i) (4 * (es.length - i)) (by wr_omega))
    sep_step -- mem[pOut + off] := u
    sep_step -- mem[pOut + off + 1] := v
    sep_step -- mem[pOut + off + 2] := v
    sep_step -- mem[pOut + off + 3] := u
    have hgu : (encPairs es)[2 * i + 1]'(by wr_omega) = (es[i]'hi_lt).1 := by
      have h := (hget_pair es i hi_lt).1
      rw [← h]; congr 1; wr_omega
    have hgv : (encPairs es)[2 * i + 2]'(by wr_omega) = (es[i]'hi_lt).2 := by
      have h := (hget_pair es i hi_lt).2
      rw [← h]; congr 1; wr_omega
    sep_apply (show Assn.list pOut (edgeCells (dupPairs (es.take i))) *
        Assn.list (pOut + 4 * i)
          (((([a, b, c, d].set 0 ((encPairs es)[2 * i + 1]'(by wr_omega))).set 1 ((encPairs es)[2 * i + 2]'(by wr_omega))).set 2 ((encPairs es)[2 * i + 2]'(by wr_omega))).set 3 ((encPairs es)[2 * i + 1]'(by wr_omega))) =
        Assn.list pOut (edgeCells (dupPairs (es.take (i + 1)))) by
      have hlen_pre : (edgeCells (dupPairs (es.take i))).length = 4 * i := by
        rw [edgeCells_dupPairs_length, List.length_take, Nat.min_eq_left (by wr_omega)]
      have hcell : edgeCells (dupPairs (es.take (i + 1))) =
          edgeCells (dupPairs (es.take i)) ++ [(es[i]'hi_lt).1, (es[i]'hi_lt).2, (es[i]'hi_lt).2, (es[i]'hi_lt).1] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some, dupPairs_append]
        simp [edgeCells, dupPairs]
      rw [hgu, hgv, hcell, Assn.list_append, hlen_pre]; rfl)
    sep_apply (show Assn.block (pOut + 4 * i + 4) (4 * (es.length - i) - 4) =
        Assn.block (pOut + 4 * (i + 1)) (4 * (es.length - (i + 1))) by congr 1 <;> wr_omega)
    sep_step -- i := i + 1
  · have hi_eq : i = es.length := by wr_omega
    subst hi_eq
    sep_apply (show Assn.block (pOut + 4 * es.length) (4 * (es.length - es.length)) = 1 by
      rw [Nat.sub_self, Nat.mul_zero]; exact Assn.block_zero _)
    rw [List.take_length]
    sep_step -- return 2 * E

/-- Counts children of node `u` (`dist[u] < dist[adj[p]]` for `p ∈ [off[u], off[u+1))`) in `O(deg(u) + 1)`. -/
wram_def tdCountChildren (pOff, pAdj, pDist, u) {
  du := mem[pDist + u]
  p := mem[pOff + u]
  pEnd := mem[pOff + u + 1]
  cnt := 0
  while p < pEnd {
    v := mem[pAdj + p]
    dv := mem[pDist + v]
    if du < dv {
      cnt := cnt + 1
    }
    p := p + 1
  }
  return cnt
}

structure CountChildrenIn where
  K : ℕ
  G : ℕ → List ℕ
  dist : List ℕ
  u : ℕ

def tdCountChildrenSpec (ws : ℕ) : Spec CountChildrenIn where
  pre := fun d args =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ),
      ⌜args = [pOff, pAdj, pDist, d.u] ∧
        d.u < d.K ∧ d.dist.length = d.K ∧
        (∀ v ∈ d.G d.u, v < d.K) ∧
        pOff + d.K + 1 < 2 ^ ws ∧
        pAdj + start d.G d.K < 2 ^ ws ∧
        pDist + d.K < 2 ^ ws ∧
        start d.G d.K + d.K + 32 < 2 ^ ws⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist
  post := fun d args cntOut =>
    ⨆ (pOff : ℕ) (pAdj : ℕ) (pDist : ℕ),
      ⌜args = [pOff, pAdj, pDist, d.u] ∧ cntOut = (treeChildren d.G d.dist d.u).length⌝ *
      Assn.adj pOff pAdj d.K d.G * Assn.list pDist d.dist

private irreducible_def CntChInv (d : CountChildrenIn) (r cnt : ℕ) : Prop :=
  r ≤ (d.G d.u).length ∧
  cnt = (((d.G d.u).take r).filter fun v => decide (d.dist.getD d.u 0 < d.dist.getD v 0)).length

set_option maxHeartbeats 700000 in
theorem tdCountChildren_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdCountChildren) :
    Meets ws prog f ((tdCountChildrenSpec ws).withCost fun d _ => 65 * (d.G d.u).length + 50) := by
  sep_enter d with hu_K hdlen hG_lt hpO_ws hpA_ws hpD_ws hws
  unfold Assn.adj
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hoff_len : (offsets d.K d.G).length = d.K + 1 := length_offsets d.K d.G
  have htgt_len : (targets d.K d.G).length = start d.G d.K := length_targets d.K d.G
  have hstart_le : start d.G (d.u + 1) ≤ start d.G d.K := start_mono d.G (by wr_omega)
  have hstart_succ : start d.G (d.u + 1) = start d.G d.u + (d.G d.u).length := start_succ d.G d.u
  have hdu_get : d.dist[d.u]'(by wr_omega) = d.dist.getD d.u 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hoff_u : (offsets d.K d.G)[d.u]'(by wr_omega) = start d.G d.u := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD d.G (by wr_omega)
  have hoff_u1 : (offsets d.K d.G)[d.u + 1]'(by wr_omega) = start d.G (d.u + 1) := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact offsets_getD d.G (by wr_omega)
  sep_step -- du := mem[pDist + u]
  subst hdu; rw [hdu_get]
  sep_step -- p := mem[pOff + u]
  subst hp_1; rw [hoff_u]
  sep_step -- pEnd := mem[pOff + u + 1]
  subst hpEnd; rw [hoff_u1]
  sep_step -- cnt := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[pOff, pAdj, pDist, d.u, d.dist.getD d.u 0, st.1, start d.G (d.u + 1),
        st.2.1, st.2.2.1, st.2.2.2],
      start d.G d.u ≤ st.1 ∧ CntChInv d (st.1 - start d.G d.u) st.2.1,
      65 * (start d.G (d.u + 1) - st.1) + 15,
      [Assn.list pOff (offsets d.K d.G), Assn.list pAdj (targets d.K d.G), Assn.list pDist d.dist]⟩ : SInv))
    (fun st => start d.G (d.u + 1) - st.1)
    from (start d.G d.u, 0, 0, 0)
    with ⟨pCur, cnt, v0, dv0⟩
  · rw [CntChInv_def] at hinv_1
    rcases hinv_1 with ⟨hr_le, hcnt_eq⟩
    wr_set r := pCur - start d.G d.u
    have hpCur_eq : pCur = start d.G d.u + r := by wr_omega
    have hr_lt : r < (d.G d.u).length := by wr_omega
    have hcnt_le : cnt ≤ r := by
      rw [hcnt_eq]; exact le_trans (List.length_filter_le _ _) (by simp [hr_le])
    have hcnt1_ws : cnt + 1 < 2 ^ ws := by wr_omega
    have hp_lt_tgt : pCur < (targets d.K d.G).length := by wr_omega
    have hv_get : (targets d.K d.G)[pCur]'hp_lt_tgt = (d.G d.u)[r]'hr_lt := by
      rw [← List.getD_eq_getElem _ 0 hp_lt_tgt, hpCur_eq, targets_getD hu_K hr_lt,
        List.getD_eq_getElem _ 0 hr_lt]
    have hv_K : (d.G d.u)[r]'hr_lt < d.K := hG_lt _ (List.getElem_mem hr_lt)
    have hdv_get : d.dist[(d.G d.u)[r]'hr_lt]'(by wr_omega) = d.dist.getD ((d.G d.u)[r]'hr_lt) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hpA_p : pAdj + pCur < 2 ^ ws := by wr_omega
    have hpD_v : pDist + (d.G d.u)[r]'hr_lt < 2 ^ ws := by wr_omega
    have hr1_eq : pCur + 1 - start d.G d.u = r + 1 := by wr_omega
    sep_step -- v := mem[pAdj + p]
    subst hv; rw [hv_get]
    sep_step -- dv := mem[pDist + v]
    subst hdv; rw [hdv_get]
    sep_step -- if du < dv
    · have hlt : d.dist.getD d.u 0 < d.dist.getD ((d.G d.u)[r]'hr_lt) 0 := hcond_1
      have hinv' : start d.G d.u ≤ pCur + 1 ∧ CntChInv d (pCur + 1 - start d.G d.u) (cnt + 1) := by
        refine ⟨by wr_omega, ?_⟩
        rw [hr1_eq, CntChInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some, List.filter_append,
          List.filter_cons, decide_eq_true hlt]; simp [hcnt_eq]
      sep_step -- cnt := cnt + 1
      sep_step -- p := p + 1
      exact hinv'.2
    · have hge : ¬ d.dist.getD d.u 0 < d.dist.getD ((d.G d.u)[r]'hr_lt) 0 := by wr_omega
      have hinv' : start d.G d.u ≤ pCur + 1 ∧ CntChInv d (pCur + 1 - start d.G d.u) cnt := by
        refine ⟨by wr_omega, ?_⟩
        rw [hr1_eq, CntChInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some, List.filter_append,
          List.filter_cons, decide_eq_false hge]; simp [hcnt_eq]
      sep_step -- skip
      sep_step -- p := p + 1
      exact hinv'.2
  · rw [CntChInv_def] at hinv_1
    rcases hinv_1 with ⟨hr_le, hcnt_eq⟩
    have hr_eq : pCur - start d.G d.u = (d.G d.u).length := by wr_omega
    rw [hr_eq, List.take_length] at hcnt_eq
    subst hcnt_eq
    sep_apply (show Assn.list pOff (offsets d.K d.G) * Assn.list pAdj (targets d.K d.G) =
        Assn.adj pOff pAdj d.K d.G from rfl)
    sep_step -- return cnt
  · rw [Nat.sub_self, CntChInv_def]; exact ⟨Nat.zero_le _, by simp⟩

/-- Deterministic Word-RAM module for `tdDupEdges` and `tdCountChildren`. -/
def tdDecodeTreeMod : Module String :=
  ⟨[
    ("tdDupEdges", fun _ => tdDupEdges),
    ("tdCountChildren", fun _ => tdCountChildren)
  ]⟩

theorem tdDecodeTreeMod_noRand : tdDecodeTreeMod.NoRand := by
  wram_no_rand

end WramDecodeTree

end MinorDecomp.Dyn
