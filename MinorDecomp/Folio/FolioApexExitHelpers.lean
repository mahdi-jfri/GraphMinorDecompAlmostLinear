/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Folio.FolioApexExitMath
import WordRAM.Sep.Tactic

/-!
# Verified Post-Sweep Exit Module for the apex-or-folio step of Lemma 14.1 (`folioApexExitMod`)

This file implements and verifies the parameter-free Word-RAM exit procedures of **the apex-or-folio
step of Lemma 14.1**:

1. **Marker-hit exit (`folioApexMarkerExit`):**
   - `folioApexExtractQuotVert`, `folioApexExtractQuotient`: compresses the stopped suffix quotient
     into the simple graph `folioApexQuotGraph ctx exposed hasY` plus `folioApexQuotVLab` and
     `folioApexQuotOrigV`.
   - `folioApexUnpackTd`: decodes `D.encode` (`WidthTest` output) into
     `(bagOffsets D, D.bags.flatten, edgeCells D.treeEdges)` matching `bagQueryInputAssn`.
   - `folioApexUnpackWitness`: parses `BagQuery`'s `encodeWitness vLists eLists` (`nV = p^2 + 1, nE
     = 0`) into `Assn.adj bOff bVerts (p^2 + 1) B`.
   - `folioApexBuildSuffixU`: builds `U_stop = (ctx.expOrd.drop t).map (origV.getD · 0)`.
   - `folioApexMarkerExit`: chains `folioApexExtractQuotient` → `WidthTest` → `folioApexUnpackTd` →
     `BagQuery` → `folioApexUnpackWitness` → `folioApexBuildSuffixU` → `folioApexExpandApexModel`,
     writing `1 :: M.encode` certifying an `apexGrid p`-minor model in `G - X`.
2. **Component-completion exit (`folioApexCompFinish`):**
   - `folioApexExtractCompVert`, `folioApexExtractCompRes`: writes
     `U_i = folioApexCompU origV ctx alive` directly to `uDst` and compresses `H[alive \ X_loc]`
     into the simple graph `folioApexCompResGraph ctx alive`.
   - `folioApexMapTdBags`: maps every bag vertex `j` of `D_loc.encode` through `U_i`, writing
     `(folioApexMapTd U_i D_loc).encode` directly to `tdDst`.
   - `folioApexCompFinish`: chains `folioApexExtractCompRes` → `WidthTest` → `folioApexMapTdBags`,
     certifying `D_i.IsInducedTreeDecomp G U_i.toFinset`, `D_i.WidthAtMost (3 * kDyn + 2)`, and
     folio preservation `folioOn G (X ∪ U_i) X d = folioOn G (X ∪ C_i) X d`.
3. **Linkable deterministic module `folioApexExitMod : Module String`:**
   Exports `"folioApexMarkerExit"` and `"folioApexCompFinish"` (`folioApexExitMod_noRand`,
   `folioApexExitMod_meets`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Mso MinorDecomp.Dyn
open MinorDecomp.FolioApexOrder MinorDecomp.FolioApexMso MinorDecomp.FolioApexSweep MinorDecomp.FolioApexExpand MinorDecomp.FolioApexGlue

@[expose] public section

namespace FolioApexExit

/-! ## Section 1: List, encoding, and separation-logic block helpers -/

private lemma list_set_pad_one (pre : List ℕ) (rem x : ℕ) (hrem : 0 < rem) :
    (pre ++ List.replicate rem 0).set pre.length x =
      (pre ++ [x]) ++ List.replicate (rem - 1) 0 := by
  rw [List.set_append, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
      show rem = (rem - 1) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero]
  simp [List.append_assoc]

private lemma list_set_pad_two (pre : List ℕ) (rem u v : ℕ) (hrem : 2 ≤ rem) :
    ((pre ++ List.replicate rem 0).set pre.length u).set (pre.length + 1) v =
      (pre ++ [u, v]) ++ List.replicate (rem - 2) 0 := by
  rw [list_set_pad_one pre rem u (by wr_omega)]
  have hlen : (pre ++ [u]).length = pre.length + 1 := by simp
  rw [← hlen, list_set_pad_one (pre ++ [u]) (rem - 1) v (by wr_omega)]
  simp [List.append_assoc, Nat.sub_sub]

private lemma edgeCells_append' (xs ys : List (ℕ × ℕ)) :
    edgeCells (xs ++ ys) = edgeCells xs ++ edgeCells ys := by
  simp [edgeCells, List.flatMap_append]

private lemma edgeCells_singleton' (e : ℕ × ℕ) :
    edgeCells [e] = [e.1, e.2] := by
  simp [edgeCells]

lemma graph_encode_split' (G : Graph) (a : ℕ) :
    Assn.list a G.encode = (a ↦ G.n) * (a + 1 ↦ G.m) * Assn.list (a + 2) (edgeCells G.edges) := by
  have henc : G.encode = [G.n, G.m] ++ edgeCells G.edges := by
    simp [Graph.encode, encPairs, edgeCells, Graph.m]
  rw [henc, Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]
  simp only [List.length_cons, List.length_nil]

lemma pt_le_block1' (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

private lemma block_merge_len' (a m n : ℕ) :
    Assn.block a m * Assn.block (a + m) n = Assn.block a (m + n) :=
  (Assn.block_add a m n).symm

lemma block_merge_eq' {a b n m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  rw [h]; exact (Assn.block_add a n m).symm

lemma block_merge2' {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h := Assn.block_add a (b - a) (c - b)
  rw [Nat.add_sub_of_le h1, show (b - a) + (c - b) = c - a by wr_omega] at h
  exact h.symm

lemma free_le_block' (a n : ℕ) : Assn.free a n ≤ Assn.block a n :=
  Assn.list_le_block List.length_replicate

private lemma list_pad_split' (a : ℕ) (xs : List ℕ) (rem : ℕ) :
    Assn.list a (xs ++ List.replicate rem 0) ≤
      Assn.list a xs * Assn.block (a + xs.length) rem := by
  rw [Assn.list_append]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block List.length_replicate)

private lemma encLists_length' (ls : List (List ℕ)) :
    (encLists ls).length = 1 + ls.length + (ls.map List.length).sum := by
  unfold encLists encList
  simp only [List.length_cons, List.length_flatMap]
  induction ls with
  | nil => simp
  | cons x tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; wr_omega

private lemma flatMap_encList_length' (ls : List (List ℕ)) :
    (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
  have := encLists_length' ls; unfold encLists at this; simp only [List.length_cons] at this; wr_omega

private lemma treeDecomp_encode_length' (D : TreeDecomp) :
    D.encode.length = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := by
  unfold TreeDecomp.encode TreeDecomp.k bagTotalSize
  rw [List.length_append, encLists_length', encPairs_length]; wr_omega

lemma decompSize_le_encode_length (D : TreeDecomp) :
    decompSize D ≤ D.encode.length := by
  have := treeDecomp_encode_length' D; unfold decompSize; wr_omega

private lemma encLists_get_len (ls : List (List ℕ)) (rest : List ℕ) {t : ℕ} (ht : t < ls.length) :
    let pos := 1 + ((ls.take t).flatMap encList).length
    (encLists ls ++ rest)[pos]'(by
      dsimp only [pos]
      rw [List.length_append, encLists_length', flatMap_encList_length', List.length_take_of_le (by wr_omega)]
      have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t ls)
      simp only [List.map_append, List.sum_append] at hsp
      wr_omega) = (ls[t]'ht).length := by
  intro pos
  have hsplit : ls = ls.take t ++ ls[t]'ht :: ls.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have henc : encLists ls ++ rest =
      (ls.length :: (ls.take t).flatMap encList) ++ ((ls[t]'ht).length :: ls[t]'ht) ++
      (ls.drop (t + 1)).flatMap encList ++ rest := by
    have heq1 : ls.flatMap encList =
        (ls.take t).flatMap encList ++ ((ls[t]'ht).length :: ls[t]'ht) ++ (ls.drop (t + 1)).flatMap encList := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]; simp [encList, List.append_assoc]
    unfold encLists; rw [heq1]; simp [List.append_assoc]
  have hlen1 : (ls.length :: (ls.take t).flatMap encList).length = pos := by simp [pos]; wr_omega
  simp only [henc]
  have hlt1 : pos < ((ls.length :: (ls.take t).flatMap encList) ++ ((ls[t]'ht).length :: ls[t]'ht)).length := by
    rw [List.length_append, hlen1, List.length_cons]; wr_omega
  have hlt2 : pos < (((ls.length :: (ls.take t).flatMap encList) ++ ((ls[t]'ht).length :: ls[t]'ht)) ++
      (ls.drop (t + 1)).flatMap encList).length := by rw [List.length_append]; wr_omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1, List.getElem_append_right (by wr_omega)]
  simp [hlen1]

private lemma encLists_get_elem (ls : List (List ℕ)) (rest : List ℕ) {t i : ℕ}
    (ht : t < ls.length) (hi : i < (ls[t]'ht).length) :
    let pos := 1 + ((ls.take t).flatMap encList).length + 1 + i
    (encLists ls ++ rest)[pos]'(by
      dsimp only [pos]
      rw [List.length_append, encLists_length', flatMap_encList_length', List.length_take_of_le (by wr_omega)]
      have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t ls)
      rw [List.drop_eq_getElem_cons ht] at hsp
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsp
      wr_omega) = (ls[t]'ht)[i]'hi := by
  intro pos
  have hsplit : ls = ls.take t ++ ls[t]'ht :: ls.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have henc : encLists ls ++ rest =
      (ls.length :: (ls.take t).flatMap encList ++ [(ls[t]'ht).length]) ++
      (ls[t]'ht) ++ (ls.drop (t + 1)).flatMap encList ++ rest := by
    have heq1 : ls.flatMap encList =
        (ls.take t).flatMap encList ++ [(ls[t]'ht).length] ++ (ls[t]'ht) ++ (ls.drop (t + 1)).flatMap encList := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons]; simp [encList, List.append_assoc]
    unfold encLists; rw [heq1]; simp [List.append_assoc]
  have hlen1 : (ls.length :: (ls.take t).flatMap encList ++ [(ls[t]'ht).length]).length =
      1 + ((ls.take t).flatMap encList).length + 1 := by simp; wr_omega
  simp only [henc]
  have hlt1 : pos < ((ls.length :: (ls.take t).flatMap encList ++ [(ls[t]'ht).length]) ++ (ls[t]'ht)).length := by
    rw [List.length_append, hlen1]; wr_omega
  have hlt2 : pos < (((ls.length :: (ls.take t).flatMap encList ++ [(ls[t]'ht).length]) ++ (ls[t]'ht)) ++
      (ls.drop (t + 1)).flatMap encList).length := by rw [List.length_append]; wr_omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1, List.getElem_append_right (by wr_omega)]
  have hsub : pos - (ls.length :: (ls.take t).flatMap encList ++ [(ls[t]'ht).length]).length = i := by
    rw [hlen1]; dsimp only [pos]; wr_omega
  simp only [hsub]

private lemma encode_get_treeEdges_len' (D : TreeDecomp) :
    let pos := (encLists D.bags).length
    D.encode[pos]'(by unfold TreeDecomp.encode; rw [List.length_append, encPairs_length]; wr_omega) =
      D.treeEdges.length := by
  intro pos; unfold TreeDecomp.encode encPairs; rw [List.getElem_append_right le_rfl]; simp

private lemma encode_get_treeEdges_cell' (D : TreeDecomp) {j : ℕ} (hj : j < 2 * D.treeEdges.length) :
    let pos := (encLists D.bags).length + 1 + j
    D.encode[pos]'(by unfold TreeDecomp.encode; rw [List.length_append, encPairs_length]; wr_omega) =
      (edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega) := by
  intro pos
  have henc : D.encode = (encLists D.bags ++ [D.treeEdges.length]) ++ edgeCells D.treeEdges := by
    simp [TreeDecomp.encode, encPairs, edgeCells, List.append_assoc]
  have hlen1 : (encLists D.bags ++ [D.treeEdges.length]).length = (encLists D.bags).length + 1 := by simp
  simp only [henc]
  rw [List.getElem_append_right (by wr_omega)]
  have hsub : pos - (encLists D.bags ++ [D.treeEdges.length]).length = j := by rw [hlen1]; dsimp only [pos]; wr_omega
  simp only [hsub]

/-! ## Section 2: Helper procedures and their specifications -/

/-! ### Procedure 1 & 2: `folioApexExtractQuotVert` and `folioApexExtractQuotient` -/

/-- Workspace (in words) of `folioApexExtractQuotient`. -/
def folioApexExtractQuotSpace (n₀ m₀ : ℕ) : ℕ :=
  6 + 5 * n₀ + 2 * m₀

/-- Scan `incNbrList H u` and append `(iu, newId[v])` for all `v` with `u < v` and `exp[v] = 1`. -/
wram_def folioApexExtractQuotVert (oS, nbS, expP, newIdP, qEdgesP, u, iu, cnt) {
  lo := mem[oS + u]
  hi := mem[oS + u + 1]
  for idx in lo .. hi {
    v := mem[nbS + idx]
    if u < v {
      ev := mem[expP + v]
      if ev {
        iv := mem[newIdP + v]
        mem[qEdgesP + cnt + cnt] := iu
        mem[qEdgesP + cnt + cnt + 1] := iv
        cnt := cnt + 1
      }
    }
    skip
  }
  return cnt
}

/-- Compress the stopped suffix quotient into `folioApexQuotGraph ctx exposed hasY`,
`folioApexQuotVLab`, and `folioApexQuotOrigV`. Writes `(nExp, mQ)` at `(h, h + 1)` and places
`newId`, `vLabQ`, `qToG`, `Q.encode` at fixed offsets from `h`, returning
`h + folioApexExtractQuotSpace n0 m0`. -/
wram_def folioApexExtractQuotient (pVert : ℕ) (oS, nbS, inXP, expP, hasYP, origVP, n0, m0, h) {
  newIdP := h + 2
  vlAddr := newIdP + n0
  qToGAddr := vlAddr + n0 + 1
  qAddr := qToGAddr + n0 + 1
  nExp := 0
  for u in 0 .. n0 {
    eu := mem[expP + u]
    if eu {
      mem[newIdP + u] := nExp
      ix := mem[inXP + u]
      mem[vlAddr + nExp] := ix
      og := mem[origVP + u]
      mem[qToGAddr + nExp] := og
      nExp := nExp + 1
    }
    skip
  }
  mem[vlAddr + nExp] := 0
  mem[qToGAddr + nExp] := 0
  qEdgesP := qAddr + 2
  cnt := 0
  for u in 0 .. n0 {
    eu := mem[expP + u]
    if eu {
      iu := mem[newIdP + u]
      cnt := pVert(oS, nbS, expP, newIdP, qEdgesP, u, iu, cnt)
    }
    skip
  }
  for u in 0 .. n0 {
    hy := mem[hasYP + u]
    if hy {
      iu := mem[newIdP + u]
      mem[qEdgesP + cnt + cnt] := iu
      mem[qEdgesP + cnt + cnt + 1] := nExp
      cnt := cnt + 1
    }
    skip
  }
  mem[qAddr] := nExp + 1
  mem[qAddr + 1] := cnt
  mem[h] := nExp
  mem[h + 1] := cnt
  return qEdgesP + m0 + m0 + n0 + n0
}

structure FolioApexExtQVertArg where
  H : Graph
  exposed : List ℕ
  u : ℕ
  pre : List (ℕ × ℕ)
  capE : ℕ

def folioApexExtractQuotVertSpec (w : ℕ) : Spec FolioApexExtQVertArg where
  pre := fun arg args => ⨆ (oS : ℕ) (nbS : ℕ) (expP : ℕ) (newIdP : ℕ) (qEdgesP : ℕ),
    let nbrs := incNbrList arg.H arg.u
    let added := nbrs.filterMap fun v =>
      if arg.u < v ∧ arg.exposed.getD v 0 = 1 then some (qNewId arg.exposed arg.u, qNewId arg.exposed v) else none
    ⌜args = [oS, nbS, expP, newIdP, qEdgesP, arg.u, qNewId arg.exposed arg.u, arg.pre.length] ∧
      10 < 2 ^ w ∧ arg.H.IsValid ∧ arg.u < arg.H.n ∧
      arg.exposed.length = arg.H.n ∧
      (∀ v < arg.H.n, arg.exposed.getD v 0 = 0 ∨ arg.exposed.getD v 0 = 1) ∧
      arg.pre.length + added.length ≤ arg.capE ∧
      oS + arg.H.n + 1 < 2 ^ w ∧ nbS + start (incNbrList arg.H) arg.H.n < 2 ^ w ∧
      expP + arg.H.n < 2 ^ w ∧ newIdP + arg.H.n < 2 ^ w ∧
      qEdgesP + 2 * arg.capE < 2 ^ w⌝ *
    Assn.adj oS nbS arg.H.n (incNbrList arg.H) *
    Assn.list expP arg.exposed *
    Assn.list newIdP (qNewIdArr arg.H.n arg.exposed) *
    Assn.list qEdgesP (edgeCells arg.pre ++ List.replicate (2 * arg.capE - 2 * arg.pre.length) 0) *
    $ ((95 * nbrs.length + 60 : ℕ) : ℤ)
  post := fun arg args ret => ⨆ (oS : ℕ) (nbS : ℕ) (expP : ℕ) (newIdP : ℕ) (qEdgesP : ℕ),
    let nbrs := incNbrList arg.H arg.u
    let added := nbrs.filterMap fun v =>
      if arg.u < v ∧ arg.exposed.getD v 0 = 1 then some (qNewId arg.exposed arg.u, qNewId arg.exposed v) else none
    let postE := arg.pre ++ added
    ⌜args = [oS, nbS, expP, newIdP, qEdgesP, arg.u, qNewId arg.exposed arg.u, arg.pre.length] ∧
      ret = postE.length⌝ *
    Assn.adj oS nbS arg.H.n (incNbrList arg.H) *
    Assn.list expP arg.exposed *
    Assn.list newIdP (qNewIdArr arg.H.n arg.exposed) *
    Assn.list qEdgesP (edgeCells postE ++ List.replicate (2 * arg.capE - 2 * postE.length) 0)

def folioApexExtractQuotientSpec (w : ℕ) (ctx : FolioApexCompCtx) (t : ℕ)
    (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)) : Spec ℕ where
  pre := fun r args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (expP : ℕ) (hasYP : ℕ) (origVP : ℕ) (h : ℕ),
    ⌜args = [oS, nbS, inXP, expP, hasYP, origVP, ctx.n₀, ctx.m₀, h] ∧
      10 < 2 ^ w ∧
      FolioApexSweepInv ctx t alive exposed hasY s ∧
      origV.length = ctx.n₀ ∧ (∀ v < ctx.n₀, origV.getD v 0 < 2 ^ w) ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      inXP + ctx.n₀ < 2 ^ w ∧ expP + ctx.n₀ < 2 ^ w ∧ hasYP + ctx.n₀ < 2 ^ w ∧
      origVP + ctx.n₀ < 2 ^ w ∧
      h + folioApexExtractQuotSpace ctx.n₀ ctx.m₀ + r < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list expP exposed *
    Assn.list hasYP hasY *
    Assn.list origVP origV *
    Assn.free h (folioApexExtractQuotSpace ctx.n₀ ctx.m₀ + r) *
    $ ((400 * ctx.n₀ + 210 * ctx.m₀ + 260 : ℕ) : ℤ)
  post := fun r args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (inXP : ℕ) (expP : ℕ) (hasYP : ℕ) (origVP : ℕ) (h : ℕ),
    let Q := folioApexQuotGraph ctx exposed hasY
    let nExp := (qVerts ctx.n₀ exposed).length
    let vlAddr := h + 2 + ctx.n₀
    let qToGAddr := vlAddr + ctx.n₀ + 1
    let qAddr := qToGAddr + ctx.n₀ + 1
    ⌜args = [oS, nbS, inXP, expP, hasYP, origVP, ctx.n₀, ctx.m₀, h] ∧
      ret = h + folioApexExtractQuotSpace ctx.n₀ ctx.m₀⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list inXP ctx.inX *
    Assn.list expP exposed *
    Assn.list hasYP hasY *
    Assn.list origVP origV *
    (h ↦ nExp) * (h + 1 ↦ Q.m) *
    Assn.block (h + 2) ctx.n₀ *
    Assn.list vlAddr (folioApexQuotVLab ctx exposed) *
    Assn.block (vlAddr + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) *
    Assn.list qToGAddr (folioApexQuotOrigV origV ctx.n₀ exposed) *
    Assn.block (qToGAddr + (nExp + 1)) (ctx.n₀ + 1 - (nExp + 1)) *
    Assn.list qAddr Q.encode *
    Assn.block (qAddr + Q.encode.length) (2 + 2 * (ctx.m₀ + ctx.n₀) - Q.encode.length) *
    Assn.free ret r

/-! ### Procedure 3: `folioApexUnpackTd` -/

/-- Workspace (in words) of `folioApexUnpackTd`: 4-word header plus 3 buffers of size `encLen`. -/
def folioApexUnpackTdSpace (encLen : ℕ) : ℕ :=
  4 + 3 * encLen

/-- Decode `D.encode` at `encAddr` (length `encLen`) into `(bagOffsets D, D.bags.flatten,
edgeCells D.treeEdges)`, writing `[D.k, boAddr, beAddr, teAddr]` at `h .. h + 3`. -/
wram_def folioApexUnpackTd (encAddr, encLen, h) {
  kBags := mem[encAddr]
  boAddr := h + 4
  beAddr := boAddr + encLen
  teAddr := beAddr + encLen
  pos := 1
  off := 0
  for t in 0 .. kBags {
    mem[boAddr + t] := off
    blen := mem[encAddr + pos]
    pos := pos + 1
    for i in 0 .. blen {
      x := mem[encAddr + pos]
      mem[beAddr + off] := x
      pos := pos + 1
      off := off + 1
    }
    skip
  }
  mem[boAddr + kBags] := off
  mT := mem[encAddr + pos]
  pos := pos + 1
  mT2 := mT + mT
  for j in 0 .. mT2 {
    x := mem[encAddr + pos]
    mem[teAddr + j] := x
    pos := pos + 1
  }
  mem[h] := kBags
  mem[h + 1] := boAddr
  mem[h + 2] := beAddr
  mem[h + 3] := teAddr
  return teAddr + encLen
}

def folioApexUnpackTdSpec (w : ℕ) : Spec (TreeDecomp × ℕ) where
  pre := fun (D, r) args => ⨆ (encAddr : ℕ) (h : ℕ),
    ⌜args = [encAddr, D.encode.length, h] ∧
      encAddr + D.encode.length < 2 ^ w ∧
      h + folioApexUnpackTdSpace D.encode.length + r < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list encAddr D.encode *
    Assn.free h (folioApexUnpackTdSpace D.encode.length + r) *
    $ ((120 * D.encode.length + 120 : ℕ) : ℤ)
  post := fun (D, r) args ret => ⨆ (encAddr : ℕ) (h : ℕ),
    let L := D.encode.length
    let boAddr := h + 4
    let beAddr := boAddr + L
    let teAddr := beAddr + L
    ⌜args = [encAddr, L, h] ∧
      ret = h + folioApexUnpackTdSpace L ∧
      D.k + 1 ≤ L ∧ bagTotalSize D ≤ L ∧ 2 * D.treeEdges.length ≤ L⌝ *
    Assn.list encAddr D.encode *
    (h ↦ D.k) * (h + 1 ↦ boAddr) * (h + 2 ↦ beAddr) * (h + 3 ↦ teAddr) *
    Assn.list boAddr (bagOffsets D) *
    Assn.block (boAddr + (D.k + 1)) (L - (D.k + 1)) *
    Assn.list beAddr D.bags.flatten *
    Assn.block (beAddr + bagTotalSize D) (L - bagTotalSize D) *
    Assn.list teAddr (edgeCells D.treeEdges) *
    Assn.block (teAddr + 2 * D.treeEdges.length) (L - 2 * D.treeEdges.length) *
    Assn.free ret r

/-! ### Procedure 4: `folioApexUnpackWitness` -/

/-- Unpack `encLists vLists` (at `witAddr`, with `vLists.length = N`) into `Assn.adj bOff bVerts N B`. -/
wram_def folioApexUnpackWitness (witAddr, N, bOff, bVerts) {
  pos := 1
  off := 0
  for b in 0 .. N {
    mem[bOff + b] := off
    len := mem[witAddr + pos]
    pos := pos + 1
    for j in 0 .. len {
      x := mem[witAddr + pos]
      mem[bVerts + off] := x
      pos := pos + 1
      off := off + 1
    }
    skip
  }
  mem[bOff + N] := off
  return 0
}

def folioApexUnpackWitnessSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × ℕ) where
  pre := fun (vLists, rest, remV) args => ⨆ (witAddr : ℕ) (bOff : ℕ) (bVerts : ℕ),
    let N := vLists.length
    let B (b : ℕ) := vLists.getD b []
    ⌜args = [witAddr, N, bOff, bVerts] ∧
      1 < 2 ^ w ∧
      witAddr + (encLists vLists ++ rest).length < 2 ^ w ∧
      bOff + N + 1 < 2 ^ w ∧
      bVerts + start B N + remV < 2 ^ w⌝ *
    Assn.list witAddr (encLists vLists ++ rest) *
    Assn.free bOff (N + 1) *
    Assn.free bVerts (start B N + remV) *
    $ ((75 * N + 65 * start B N + 60 : ℕ) : ℤ)
  post := fun (vLists, rest, remV) args _ => ⨆ (witAddr : ℕ) (bOff : ℕ) (bVerts : ℕ),
    let N := vLists.length
    let B (b : ℕ) := vLists.getD b []
    ⌜args = [witAddr, N, bOff, bVerts]⌝ *
    Assn.list witAddr (encLists vLists ++ rest) *
    Assn.adj bOff bVerts N B *
    Assn.free (bVerts + start B N) remV

/-! ### Procedure 5: `folioApexBuildSuffixU` -/

/-- Build `U_stop = (expOrd.drop t).map (origV.getD · 0)` at `uDst`. -/
wram_def folioApexBuildSuffixU (expOrdP, origVP, t, c, uDst) {
  len := c - t
  for i in 0 .. len {
    v := mem[expOrdP + t + i]
    g := mem[origVP + v]
    mem[uDst + i] := g
  }
  return 0
}

def folioApexBuildSuffixUSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n₀, expOrd, origV, t) args => ⨆ (expOrdP : ℕ) (origVP : ℕ) (uDst : ℕ),
    ⌜args = [expOrdP, origVP, t, expOrd.length, uDst] ∧
      1 < 2 ^ w ∧ t ≤ expOrd.length ∧ expOrd.length ≤ n₀ ∧
      origV.length = n₀ ∧
      (∀ v ∈ expOrd, v < n₀) ∧
      expOrdP + n₀ < 2 ^ w ∧ origVP + n₀ < 2 ^ w ∧ uDst + (expOrd.length - t) < 2 ^ w⌝ *
    Assn.list expOrdP (padList n₀ expOrd) *
    Assn.list origVP origV *
    Assn.free uDst (expOrd.length - t) *
    $ ((55 * (expOrd.length - t) + 35 : ℕ) : ℤ)
  post := fun (n₀, expOrd, origV, t) args _ => ⨆ (expOrdP : ℕ) (origVP : ℕ) (uDst : ℕ),
    ⌜args = [expOrdP, origVP, t, expOrd.length, uDst]⌝ *
    Assn.list expOrdP (padList n₀ expOrd) *
    Assn.list origVP origV *
    Assn.list uDst ((expOrd.drop t).map fun v => origV.getD v 0)

/-! ### Procedure 6 & 7: `folioApexExtractCompVert` and `folioApexExtractCompRes` -/

/-- Workspace (in words) of `folioApexExtractCompRes`. -/
def folioApexExtractCompSpace (n₀ m₀ : ℕ) : ℕ :=
  4 + 2 * n₀ + 2 * m₀

/-- Scan `incNbrList H u` and append `(iu, newId[v])` for `u < v` and `keep[v] = 1`. -/
wram_def folioApexExtractCompVert (oS, nbS, keepP, newIdP, fEdgesP, u, iu, cnt) {
  lo := mem[oS + u]
  hi := mem[oS + u + 1]
  for idx in lo .. hi {
    v := mem[nbS + idx]
    if u < v {
      kv := mem[keepP + v]
      if kv {
        iv := mem[newIdP + v]
        mem[fEdgesP + cnt + cnt] := iu
        mem[fEdgesP + cnt + cnt + 1] := iv
        cnt := cnt + 1
      }
    }
    skip
  }
  return cnt
}

/-- Compress surviving non-`X` vertices into `U_i` (written directly to `uDst`) and
`F_comp = folioApexCompResGraph ctx alive` (written at `h + 2 + 2 * n0`), writing `(nC, mC)` at
`(h, h + 1)`. -/
wram_def folioApexExtractCompRes (pVert : ℕ) (oS, nbS, aliveP, inXP, origVP, n0, m0, uDst, h) {
  keepP := h + 2
  newIdP := keepP + n0
  fAddr := newIdP + n0
  nC := 0
  for u in 0 .. n0 {
    au := mem[aliveP + u]
    ix := mem[inXP + u]
    if au {
      if ix == 0 {
        mem[keepP + u] := 1
        mem[newIdP + u] := nC
        og := mem[origVP + u]
        mem[uDst + nC] := og
        nC := nC + 1
      }
    }
    skip
  }
  fEdgesP := fAddr + 2
  cnt := 0
  for u in 0 .. n0 {
    ku := mem[keepP + u]
    if ku {
      iu := mem[newIdP + u]
      cnt := pVert(oS, nbS, keepP, newIdP, fEdgesP, u, iu, cnt)
    }
    skip
  }
  mem[fAddr] := nC
  mem[fAddr + 1] := cnt
  mem[h] := nC
  mem[h + 1] := cnt
  return fEdgesP + m0 + m0
}

/-- `0/1` keep indicator array for `cVerts`. -/
def cKeepArr (n₀ : ℕ) (alive inX : List ℕ) : List ℕ :=
  (List.range n₀).map fun u => if alive.getD u 0 = 1 ∧ inX.getD u 0 = 0 then 1 else 0

/-- Compressed ID array for `cVerts`. -/
def cNewIdArr (n₀ : ℕ) (alive inX : List ℕ) : List ℕ :=
  (List.range n₀).map fun u => if alive.getD u 0 = 1 ∧ inX.getD u 0 = 0 then cNewId alive inX u else 0

structure FolioApexExtCVertArg where
  H : Graph
  alive : List ℕ
  inX : List ℕ
  u : ℕ
  pre : List (ℕ × ℕ)
  capE : ℕ

def folioApexExtractCompVertSpec (w : ℕ) : Spec FolioApexExtCVertArg where
  pre := fun arg args => ⨆ (oS : ℕ) (nbS : ℕ) (keepP : ℕ) (newIdP : ℕ) (fEdgesP : ℕ),
    let nbrs := incNbrList arg.H arg.u
    let added := nbrs.filterMap fun v =>
      if arg.u < v ∧ arg.alive.getD v 0 = 1 ∧ arg.inX.getD v 0 = 0 then
        some (cNewId arg.alive arg.inX arg.u, cNewId arg.alive arg.inX v)
      else none
    ⌜args = [oS, nbS, keepP, newIdP, fEdgesP, arg.u, cNewId arg.alive arg.inX arg.u, arg.pre.length] ∧
      10 < 2 ^ w ∧ arg.H.IsValid ∧ arg.u < arg.H.n ∧
      arg.pre.length + added.length ≤ arg.capE ∧
      oS + arg.H.n + 1 < 2 ^ w ∧ nbS + start (incNbrList arg.H) arg.H.n < 2 ^ w ∧
      keepP + arg.H.n < 2 ^ w ∧ newIdP + arg.H.n < 2 ^ w ∧
      fEdgesP + 2 * arg.capE < 2 ^ w⌝ *
    Assn.adj oS nbS arg.H.n (incNbrList arg.H) *
    Assn.list keepP (cKeepArr arg.H.n arg.alive arg.inX) *
    Assn.list newIdP (cNewIdArr arg.H.n arg.alive arg.inX) *
    Assn.list fEdgesP (edgeCells arg.pre ++ List.replicate (2 * arg.capE - 2 * arg.pre.length) 0) *
    $ ((95 * nbrs.length + 60 : ℕ) : ℤ)
  post := fun arg args ret => ⨆ (oS : ℕ) (nbS : ℕ) (keepP : ℕ) (newIdP : ℕ) (fEdgesP : ℕ),
    let nbrs := incNbrList arg.H arg.u
    let added := nbrs.filterMap fun v =>
      if arg.u < v ∧ arg.alive.getD v 0 = 1 ∧ arg.inX.getD v 0 = 0 then
        some (cNewId arg.alive arg.inX arg.u, cNewId arg.alive arg.inX v)
      else none
    let postE := arg.pre ++ added
    ⌜args = [oS, nbS, keepP, newIdP, fEdgesP, arg.u, cNewId arg.alive arg.inX arg.u, arg.pre.length] ∧
      ret = postE.length⌝ *
    Assn.adj oS nbS arg.H.n (incNbrList arg.H) *
    Assn.list keepP (cKeepArr arg.H.n arg.alive arg.inX) *
    Assn.list newIdP (cNewIdArr arg.H.n arg.alive arg.inX) *
    Assn.list fEdgesP (edgeCells postE ++ List.replicate (2 * arg.capE - 2 * postE.length) 0)

def folioApexExtractCompResSpec (w : ℕ) (ctx : FolioApexCompCtx)
    (alive exposed hasY origV : List ℕ) (s : ColoredGraph (ctx.a + 1)) : Spec (ℕ × ℕ) where
  pre := fun (uRem, r) args =>
    ⨆ (oS : ℕ) (nbS : ℕ) (aliveP : ℕ) (inXP : ℕ) (origVP : ℕ) (uDst : ℕ) (h : ℕ),
    ⌜args = [oS, nbS, aliveP, inXP, origVP, ctx.n₀, ctx.m₀, uDst, h] ∧
      10 < 2 ^ w ∧
      FolioApexSweepInv ctx (ctx.c - 1) alive exposed hasY s ∧
      origV.length = ctx.n₀ ∧ (∀ v < ctx.n₀, origV.getD v 0 < 2 ^ w) ∧
      oS + ctx.n₀ + 1 < 2 ^ w ∧ nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w ∧
      aliveP + ctx.n₀ < 2 ^ w ∧ inXP + ctx.n₀ < 2 ^ w ∧ origVP + ctx.n₀ < 2 ^ w ∧
      uDst + ctx.c + uRem < 2 ^ w ∧
      h + folioApexExtractCompSpace ctx.n₀ ctx.m₀ + r < 2 ^ w⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list aliveP alive *
    Assn.list inXP ctx.inX *
    Assn.list origVP origV *
    Assn.free uDst (ctx.c + uRem) *
    Assn.free h (folioApexExtractCompSpace ctx.n₀ ctx.m₀ + r) *
    $ ((340 * ctx.n₀ + 210 * ctx.m₀ + 260 : ℕ) : ℤ)
  post := fun (uRem, r) args ret =>
    ⨆ (oS : ℕ) (nbS : ℕ) (aliveP : ℕ) (inXP : ℕ) (origVP : ℕ) (uDst : ℕ) (h : ℕ),
    let F := folioApexCompResGraph ctx alive
    let U_i := folioApexCompU origV ctx alive
    let fAddr := h + 2 + 2 * ctx.n₀
    ⌜args = [oS, nbS, aliveP, inXP, origVP, ctx.n₀, ctx.m₀, uDst, h] ∧
      ret = h + folioApexExtractCompSpace ctx.n₀ ctx.m₀ ∧
      U_i.length = F.n ∧ F.n ≤ ctx.c ∧ F.m ≤ ctx.m₀⌝ *
    Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) *
    Assn.list aliveP alive *
    Assn.list inXP ctx.inX *
    Assn.list origVP origV *
    Assn.list uDst U_i *
    Assn.free (uDst + U_i.length) (ctx.c - U_i.length + uRem) *
    (h ↦ F.n) * (h + 1 ↦ F.m) *
    Assn.block (h + 2) (2 * ctx.n₀) *
    Assn.list fAddr F.encode *
    Assn.block (fAddr + F.encode.length) (2 + 2 * ctx.m₀ - F.encode.length) *
    Assn.free ret r

/-! ### Procedure 8: `folioApexMapTdBags` -/

/-- Map every bag vertex `j` in `D.encode` (at `encAddr`) through `uGAddr[j]`, writing
`(folioApexMapTd U D).encode` at `outAddr` and returning `D.encode.length`. -/
wram_def folioApexMapTdBags (encAddr, uGAddr, outAddr) {
  kBags := mem[encAddr]
  mem[outAddr] := kBags
  pos := 1
  for t in 0 .. kBags {
    blen := mem[encAddr + pos]
    mem[outAddr + pos] := blen
    pos := pos + 1
    for i in 0 .. blen {
      j := mem[encAddr + pos]
      v := mem[uGAddr + j]
      mem[outAddr + pos] := v
      pos := pos + 1
    }
    skip
  }
  mT := mem[encAddr + pos]
  mem[outAddr + pos] := mT
  pos := pos + 1
  mT2 := mT + mT
  for j in 0 .. mT2 {
    x := mem[encAddr + pos]
    mem[outAddr + pos] := x
    pos := pos + 1
  }
  return pos
}

def folioApexMapTdBagsSpec (w : ℕ) : Spec (TreeDecomp × List ℕ × ℕ) where
  pre := fun (D, U, rem) args => ⨆ (encAddr : ℕ) (uGAddr : ℕ) (outAddr : ℕ),
    ⌜args = [encAddr, uGAddr, outAddr] ∧
      1 < 2 ^ w ∧
      (∀ b ∈ D.bags, ∀ j ∈ b, j < U.length) ∧
      encAddr + D.encode.length < 2 ^ w ∧
      uGAddr + U.length < 2 ^ w ∧
      outAddr + D.encode.length + rem < 2 ^ w⌝ *
    Assn.list encAddr D.encode *
    Assn.list uGAddr U *
    Assn.free outAddr (D.encode.length + rem) *
    $ ((80 * D.encode.length + 80 : ℕ) : ℤ)
  post := fun (D, U, rem) args ret => ⨆ (encAddr : ℕ) (uGAddr : ℕ) (outAddr : ℕ),
    ⌜args = [encAddr, uGAddr, outAddr] ∧ ret = D.encode.length⌝ *
    Assn.list encAddr D.encode *
    Assn.list uGAddr U *
    Assn.list outAddr (folioApexMapTd U D).encode *
    Assn.free (outAddr + D.encode.length) rem

/-! ## Section 3: Verification of all 8 helper procedures -/

private lemma qNewIdArr_length (n₀ : ℕ) (exposed : List ℕ) :
    (qNewIdArr n₀ exposed).length = n₀ := by simp [qNewIdArr]

private lemma qNewIdArr_getElem {n₀ v : ℕ} {exposed : List ℕ} (hv : v < n₀)
    (hexp : exposed.getD v 0 = 1) :
    (qNewIdArr n₀ exposed)[v]'(by rw [qNewIdArr_length]; exact hv) = qNewId exposed v := by
  simp only [qNewIdArr, List.getElem_map, List.getElem_range]
  rw [ite_eq_left hexp]

theorem folioApexExtractQuotVert_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexExtractQuotVert) :
    Meets w prog f (folioApexExtractQuotVertSpec w) := by
  sep_enter arg with h10 hVal hu hexpLen hexpBin hcap hoS hnbS hexpP hnewIdP hqEdgesP
  wr_set nbrs := incNbrList arg.H arg.u
  wr_set lo0 := start (incNbrList arg.H) arg.u
  wr_set iu := qNewId arg.exposed arg.u
  let stepFn (v : ℕ) : Option (ℕ × ℕ) :=
    if arg.u < v ∧ arg.exposed.getD v 0 = 1 then some (iu, qNewId arg.exposed v) else none
  sep_apply (adj_eq oS nbS arg.H.n (incNbrList arg.H)).symm
  have hlo_len := length_offsets arg.H.n (incNbrList arg.H)
  have hnb_len := length_targets arg.H.n (incNbrList arg.H)
  have hO0 : (offsets arg.H.n (incNbrList arg.H))[arg.u]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets arg.H.n (incNbrList arg.H))[arg.u + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step -- lo
  sep_step -- hi
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
  have hfm_mono : ∀ k ≤ nbrs.length, ((nbrs.take k).filterMap stepFn).length ≤ (nbrs.filterMap stepFn).length := by
    intro k hk
    have hsp := congrArg (fun l => (l.filterMap stepFn).length) (List.take_append_drop k nbrs)
    rw [List.filterMap_append, List.length_append] at hsp; wr_omega
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ) =>
    let cur := arg.pre ++ (nbrs.take (idx - lo0)).filterMap stepFn
    ⟨[oS, nbS, expP, newIdP, qEdgesP, arg.u, iu, cur.length, lo0, lo0 + nbrs.length, idx,
      tmp.1, tmp.2.1, tmp.2.2],
      lo0 ≤ idx ∧ idx ≤ lo0 + nbrs.length,
      85 * (lo0 + nbrs.length - idx) + 25,
      [Assn.list oS (offsets arg.H.n (incNbrList arg.H)),
       Assn.list nbS (targets arg.H.n (incNbrList arg.H)),
       Assn.list expP arg.exposed,
       Assn.list newIdP (qNewIdArr arg.H.n arg.exposed),
       Assn.list qEdgesP (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0)]⟩)
    with ⟨v_t, ev_t, iv_t⟩
  · wr_set j := idx - lo0
    have hj_lt : j < nbrs.length := by wr_omega
    have hlo_eq : lo0 + j = idx := by wr_omega
    wr_set vj := nbrs[j]'hj_lt
    have hidx_lt : idx < (targets arg.H.n (incNbrList arg.H)).length := by
      rw [hnb_len]
      have hst := start_mono (incNbrList arg.H) (show arg.u + 1 ≤ arg.H.n by wr_omega)
      rw [start_succ] at hst
      dsimp only [lo0, nbrs] at *; wr_omega
    have hget_nb : (targets arg.H.n (incNbrList arg.H))[idx]'hidx_lt = vj := by
      have h1 := targets_getD (n := arg.H.n) (G := incNbrList arg.H) hu (show j < (incNbrList arg.H arg.u).length from hj_lt)
      rw [← List.getD_eq_getElem _ 0, ← hlo_eq, h1, List.getD_eq_getElem _ _ hj_lt]
    have hvj_lt : vj < arg.H.n := incNbrList_lt hVal (List.getElem_mem hj_lt)
    wr_set cur := arg.pre ++ (nbrs.take j).filterMap stepFn
    have hcap' : arg.pre.length + (nbrs.filterMap stepFn).length ≤ arg.capE := hcap
    have hcur_le : cur.length ≤ arg.capE := by
      simp only [cur, List.length_append]
      have h1 := hfm_mono j (by wr_omega); wr_omega
    have htake : nbrs.take (idx + 1 - lo0) = nbrs.take j ++ [vj] := by
      rw [show idx + 1 - lo0 = j + 1 by wr_omega]; exact List.take_succ_eq_append_getElem hj_lt
    sep_step -- v := mem[nbS + idx]
    rw [hget_nb] at hv; subst hv
    sep_step -- if u < vj
    · have hvj_exp : vj < arg.exposed.length := by wr_omega
      sep_step -- seq_assoc
      sep_step -- ev := mem[expP + vj]
      subst hev
      sep_step -- if ev
      · have hev1 : arg.exposed.getD vj 0 = 1 :=
          (hexpBin vj hvj_lt).resolve_left (by rw [List.getD_eq_getElem _ 0 hvj_exp]; exact hcond_1)
        have hstep_eq : stepFn vj = some (iu, qNewId arg.exposed vj) := by
          simp only [stepFn, hcond, hev1, and_self, ↓reduceIte]
        have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn =
            cur ++ [(iu, qNewId arg.exposed vj)] := by
          rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_eq]
          simp [cur, List.append_assoc]
        have hcur_lt_cap : cur.length < arg.capE := by
          have h1 := hfm_mono (j + 1) (by wr_omega)
          have h2 : ((nbrs.take (j + 1)).filterMap stepFn).length =
              ((nbrs.take j).filterMap stepFn).length + 1 := by
            rw [List.take_succ_eq_append_getElem hj_lt, List.filterMap_append, List.filterMap_cons,
                List.filterMap_nil, hstep_eq]; simp
          simp only [cur, List.length_append] at *
          wr_omega
        have hvj_nid : vj < (qNewIdArr arg.H.n arg.exposed).length := by rw [qNewIdArr_length]; exact hvj_lt
        have hiv_get : (qNewIdArr arg.H.n arg.exposed)[vj]'hvj_nid =
            qNewId arg.exposed vj := qNewIdArr_getElem hvj_lt hev1
        have hiu_lt : iu < 2 ^ w := by
          have : iu ≤ arg.H.n := by
            have := List.length_filter_le (fun w => decide (arg.exposed.getD w 0 = 1)) (List.range arg.u)
            simp only [List.length_range] at this; unfold iu qNewId; wr_omega
          wr_omega
        have hiv_lt : qNewId arg.exposed vj < 2 ^ w := by
          have : qNewId arg.exposed vj ≤ arg.H.n := by
            have := List.length_filter_le (fun w => decide (arg.exposed.getD w 0 = 1)) (List.range vj)
            simp only [List.length_range] at this; unfold qNewId; wr_omega
          wr_omega
        have hbuf_len : (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0).length = 2 * arg.capE := by
          rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
        sep_step -- seq_assoc
        sep_step -- iv := mem[newIdP + vj]
        rw [hiv_get] at hiv; subst hiv
        sep_step; sep_step -- seq_assoc + mem[qEdgesP + cnt + cnt] := iu
        sep_step; sep_step -- seq_assoc + mem[qEdgesP + cnt + cnt + 1] := iv
        sep_step -- cnt := cnt + 1
        subst hcnt
        have hbuf_upd :
            ((edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0).set
              (cur.length + cur.length) iu).set (cur.length + cur.length + 1) (qNewId arg.exposed vj) =
            edgeCells (cur ++ [(iu, qNewId arg.exposed vj)]) ++
              List.replicate (2 * arg.capE - 2 * (cur ++ [(iu, qNewId arg.exposed vj)]).length) 0 := by
          have hlen_ec : (edgeCells cur).length = cur.length + cur.length := length_edgeCells cur
          have hset := list_set_pad_two (edgeCells cur) (2 * arg.capE - 2 * cur.length) iu (qNewId arg.exposed vj) (by wr_omega)
          rw [hlen_ec] at hset
          rw [hset]; conv_rhs => rw [edgeCells_append', edgeCells_singleton']
          simp only [List.length_append, List.length_singleton, List.append_assoc,
            show 2 * arg.capE - 2 * cur.length - 2 = 2 * arg.capE - 2 * (cur.length + 1) by wr_omega]
        rw [hbuf_upd, ← hcur_next]
        have hcur_len_eq : cur.length + 1 = (arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn).length := by
          rw [hcur_next]; simp
        rw [hcur_len_eq]
        sep_run
      · have hev0 : arg.exposed.getD vj 0 ≠ 1 := by rw [List.getD_eq_getElem _ 0 hvj_exp]; wr_omega
        have hstep_none : stepFn vj = none := by unfold stepFn; rw [ite_eq_right (by wr_omega)]
        have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn = cur := by
          rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_none]; simp [cur]
        rw [hcur_next]; sep_run
    · have hstep_none : stepFn vj = none := by unfold stepFn; rw [ite_eq_right (by wr_omega)]
      have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn = cur := by
        rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_none]; simp [cur]
      rw [hcur_next]; sep_run
  · have hfin : lo0 + nbrs.length - lo0 = nbrs.length := by wr_omega
    rw [hfin, List.take_length]
    sep_apply adj_eq oS nbS arg.H.n (incNbrList arg.H)
    sep_run

set_option maxHeartbeats 1200000 in
theorem folioApexExtractQuotient_meets {w : ℕ} {prog : Program} {f pVert : ℕ}
    {ctx : FolioApexCompCtx} {t : ℕ} {alive exposed hasY origV : List ℕ} {s : ColoredGraph (ctx.a + 1)}
    (hp : prog.procs[f]? = some (folioApexExtractQuotient pVert))
    (hVert : Meets w prog pVert (folioApexExtractQuotVertSpec w)) :
    Meets w prog f (folioApexExtractQuotientSpec w ctx t alive exposed hasY origV s) := by
  sep_enter r with h10 hinv horigLen horigW hoS hnbS hinXP hexpP hhasYP horigVP hhF
  wr_set nExp := (qVerts ctx.n₀ exposed).length
  wr_set capE := ctx.m₀ + ctx.n₀
  have hsp_eq : folioApexExtractQuotSpace ctx.n₀ ctx.m₀ =
      2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 2 + 2 * capE := by
    unfold folioApexExtractQuotSpace; dsimp only [capE]; wr_omega
  rw [show folioApexExtractQuotSpace ctx.n₀ ctx.m₀ + r =
      2 + (ctx.n₀ + ((ctx.n₀ + 1) + ((ctx.n₀ + 1) + (1 + (1 + (2 * capE + r)))))) by wr_omega]
  sep_apply Assn.free_add' h 2 (ctx.n₀ + ((ctx.n₀ + 1) + ((ctx.n₀ + 1) + (1 + (1 + (2 * capE + r))))))
  sep_apply Assn.free_add' (h + 2) ctx.n₀ ((ctx.n₀ + 1) + ((ctx.n₀ + 1) + (1 + (1 + (2 * capE + r)))))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀) (ctx.n₀ + 1) ((ctx.n₀ + 1) + (1 + (1 + (2 * capE + r))))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + (ctx.n₀ + 1)) (ctx.n₀ + 1) (1 + (1 + (2 * capE + r)))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1)) 1 (1 + (2 * capE + r))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 1) 1 (2 * capE + r)
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) + 1 + 1) (2 * capE) r
  wr_set newIdP := h + 2
  wr_set vlAddr := newIdP + ctx.n₀
  wr_set qToGAddr := vlAddr + ctx.n₀ + 1
  wr_set qAddr := qToGAddr + ctx.n₀ + 1
  have hqAddr_eq : h + 2 + ctx.n₀ + (ctx.n₀ + 1) + (ctx.n₀ + 1) = qAddr := by dsimp [qAddr, qToGAddr, vlAddr, newIdP]; wr_omega
  rw [hqAddr_eq, show vlAddr + (ctx.n₀ + 1) = qToGAddr by dsimp [qToGAddr]; wr_omega,
      show qAddr + 1 + 1 = qAddr + 2 by wr_omega]
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- Pass 1: build `newId`, `vLabQ`, `qToG`
  let qvP (k : ℕ) := (List.range k).filter fun u => decide (exposed.getD u 0 = 1)
  let nidP (k : ℕ) := (List.range k).map (fun u => if exposed.getD u 0 = 1 then qNewId exposed u else 0) ++
    List.replicate (ctx.n₀ - k) 0
  let vlP (k : ℕ) := (qvP k).map (fun u => ctx.inX.getD u 0) ++ List.replicate (ctx.n₀ + 1 - (qvP k).length) 0
  let ogP (k : ℕ) := (qvP k).map (fun u => origV.getD u 0) ++ List.replicate (ctx.n₀ + 1 - (qvP k).length) 0
  have hqv_le : ∀ k ≤ ctx.n₀, (qvP k).length ≤ k := fun k _ => by
    unfold qvP; exact (List.length_filter_le _ _).trans (by simp)
  have hnid0 : Assn.free newIdP ctx.n₀ = Assn.list newIdP (nidP 0) := by simp [Assn.free, nidP]
  have hvl0 : Assn.free vlAddr (ctx.n₀ + 1) = Assn.list vlAddr (vlP 0) := by simp [Assn.free, vlP, qvP]
  have hog0 : Assn.free qToGAddr (ctx.n₀ + 1) = Assn.list qToGAddr (ogP 0) := by simp [Assn.free, ogP, qvP]
  rw [hnid0, hvl0, hog0]
  sep_for (fun u (tmp : ℕ × ℕ × ℕ) =>
    ⟨[oS, nbS, inXP, expP, hasYP, origVP, ctx.n₀, ctx.m₀, h, newIdP, vlAddr, qToGAddr, qAddr,
      (qvP u).length, u, tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0, 0],
      u ≤ ctx.n₀,
      115 * (ctx.n₀ - u) + 255 * ctx.n₀ + 210 * ctx.m₀ + 220,
      [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
       Assn.list inXP ctx.inX, Assn.list expP exposed, Assn.list hasYP hasY, Assn.list origVP origV,
       Assn.free h 2, Assn.list newIdP (nidP u), Assn.list vlAddr (vlP u), Assn.list qToGAddr (ogP u),
       Assn.free qAddr 1, Assn.free (qAddr + 1) 1, Assn.free (qAddr + 2) (2 * capE),
       Assn.free (qAddr + 2 + 2 * capE) r]⟩)
    with ⟨eu_t, ix_t, og_t⟩
  · have hqvu_le := hqv_le u (by wr_omega)
    have hnid_len : (nidP u).length = ctx.n₀ := by simp [nidP]; wr_omega
    have hvl_len : (vlP u).length = ctx.n₀ + 1 := by simp [vlP]; wr_omega
    have hog_len : (ogP u).length = ctx.n₀ + 1 := by simp [ogP]; wr_omega
    have hu_exp : u < exposed.length := by rw [hinv.exposed_len]; exact hhi
    sep_step -- eu := mem[expP + u]
    sep_step -- if eu
    · have hexp1 : exposed.getD u 0 = 1 :=
        (hinv.exposed_bin u hhi).resolve_left (by rw [List.getD_eq_getElem _ 0 hu_exp]; exact hcond)
      have hqv_step : qvP (u + 1) = qvP u ++ [u] := by
        simp only [qvP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
          hexp1, decide_true, ↓reduceIte]
      have hnid_step : (nidP u).set u (qvP u).length = nidP (u + 1) := by
        have hlen1 : ((List.range u).map fun w => if exposed.getD w 0 = 1 then qNewId exposed w else 0).length = u := by simp
        have hset := list_set_pad_one ((List.range u).map fun w => if exposed.getD w 0 = 1 then qNewId exposed w else 0)
          (ctx.n₀ - u) (qvP u).length (by wr_omega)
        rw [hlen1] at hset
        unfold nidP
        rw [hset, List.range_succ, List.map_append, List.map_singleton, ite_eq_left hexp1,
            show ctx.n₀ - u - 1 = ctx.n₀ - (u + 1) by wr_omega]
        rfl
      have hix_get : ctx.inX[u]'(by rw [ctx.hInX_len]; exact hhi) = ctx.inX.getD u 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hog_get : origV[u]'(by rw [horigLen]; exact hhi) = origV.getD u 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have hvl_step : (vlP u).set (qvP u).length (ctx.inX.getD u 0) = vlP (u + 1) := by
        have hlen1 : ((qvP u).map fun w => ctx.inX.getD w 0).length = (qvP u).length := by simp
        have hset := list_set_pad_one ((qvP u).map fun w => ctx.inX.getD w 0)
          (ctx.n₀ + 1 - (qvP u).length) (ctx.inX.getD u 0) (by wr_omega)
        rw [hlen1] at hset
        unfold vlP
        rw [hset, hqv_step, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
            show ctx.n₀ + 1 - (qvP u).length - 1 = ctx.n₀ + 1 - ((qvP u).length + 1) by wr_omega]
      have hog_step : (ogP u).set (qvP u).length (origV.getD u 0) = ogP (u + 1) := by
        have hlen1 : ((qvP u).map fun w => origV.getD w 0).length = (qvP u).length := by simp
        have hset := list_set_pad_one ((qvP u).map fun w => origV.getD w 0)
          (ctx.n₀ + 1 - (qvP u).length) (origV.getD u 0) (by wr_omega)
        rw [hlen1] at hset
        unfold ogP
        rw [hset, hqv_step, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
            show ctx.n₀ + 1 - (qvP u).length - 1 = ctx.n₀ + 1 - ((qvP u).length + 1) by wr_omega]
      have hu_inX : u < ctx.inX.length := by rw [ctx.hInX_len]; exact hhi
      have hu_orig : u < origV.length := by rw [horigLen]; exact hhi
      sep_step; sep_step -- seq_assoc + mem[newIdP + u] := nExp
      sep_step; sep_step -- seq_assoc + ix := mem[inXP + u]
      rw [hix_get] at hix; subst hix
      sep_step; sep_step -- seq_assoc + mem[vlAddr + nExp] := ix
      sep_step; sep_step -- seq_assoc + og := mem[origVP + u]
      rw [hog_get]
      sep_step; sep_step -- seq_assoc + mem[qToGAddr + nExp] := og
      sep_step -- nExp := nExp + 1
      subst hnExp_1
      rw [hnid_step, hvl_step, hog_step, show (qvP u).length + 1 = (qvP (u + 1)).length by rw [hqv_step]; simp]
      sep_run
    · have hexp0 : exposed.getD u 0 ≠ 1 := by rw [List.getD_eq_getElem _ 0 hu_exp]; wr_omega
      have hqv_step : qvP (u + 1) = qvP u := by
        simp only [qvP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_false hexp0, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hnid_step : nidP (u + 1) = nidP u := by
        unfold nidP
        rw [List.range_succ, List.map_append, List.map_singleton, ite_eq_right hexp0,
            List.append_assoc, show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega,
            List.replicate_succ, List.cons_append, List.nil_append]
      have hvl_eq : vlP (u + 1) = vlP u := by simp [vlP, hqv_step]
      have hog_eq : ogP (u + 1) = ogP u := by simp [ogP, hqv_step]
      rw [← hqv_step, ← hnid_step, ← hvl_eq, ← hog_eq]
      sep_run
  · -- After Pass 1: write trailing `0` at `vlAddr + nExp` and `qToGAddr + nExp`
    have hqv_fin : qvP ctx.n₀ = qVerts ctx.n₀ exposed := rfl
    have hnid_fin : nidP ctx.n₀ = qNewIdArr ctx.n₀ exposed := by simp [nidP, qNewIdArr]
    rw [hqv_fin, hnid_fin]
    have hvl_fin : (vlP ctx.n₀).set nExp 0 =
        folioApexQuotVLab ctx exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0 := by
      unfold vlP folioApexQuotVLab
      have hlen1 : ((qVerts ctx.n₀ exposed).map fun u => ctx.inX.getD u 0).length = nExp := by simp [nExp]
      have hne_le := qVerts_length_le ctx.n₀ exposed
      have hset := list_set_pad_one ((qVerts ctx.n₀ exposed).map fun u => ctx.inX.getD u 0)
        (ctx.n₀ + 1 - nExp) 0 (by wr_omega)
      rw [hlen1] at hset
      rw [hqv_fin, hset, show ctx.n₀ + 1 - nExp - 1 = ctx.n₀ + 1 - (nExp + 1) by wr_omega]
    have hog_fin : (ogP ctx.n₀).set nExp 0 =
        folioApexQuotOrigV origV ctx.n₀ exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0 := by
      unfold ogP folioApexQuotOrigV
      have hlen1 : ((qVerts ctx.n₀ exposed).map fun u => origV.getD u 0).length = nExp := by simp [nExp]
      have hne_le := qVerts_length_le ctx.n₀ exposed
      have hset := list_set_pad_one ((qVerts ctx.n₀ exposed).map fun u => origV.getD u 0)
        (ctx.n₀ + 1 - nExp) 0 (by wr_omega)
      rw [hlen1] at hset
      rw [hqv_fin, hset, show ctx.n₀ + 1 - nExp - 1 = ctx.n₀ + 1 - (nExp + 1) by wr_omega]
    have hne_le := qVerts_length_le ctx.n₀ exposed
    have hvl_len : (vlP ctx.n₀).length = ctx.n₀ + 1 := by simp [vlP, hqv_fin]; wr_omega
    have hog_len : (ogP ctx.n₀).length = ctx.n₀ + 1 := by simp [ogP, hqv_fin]; wr_omega
    sep_step -- mem[vlAddr + nExp] := 0
    sep_step -- mem[qToGAddr + nExp] := 0
    rw [hvl_fin, hog_fin]
    sep_step -- qEdgesP := qAddr + 2
    sep_step -- cnt := 0
    -- Pass 2: exposed-to-exposed edges via `folioApexExtractQuotVert`
    let qE_pre (k : ℕ) : List (ℕ × ℕ) := (List.range k).flatMap fun u => qEdgesVert ctx.H exposed u
    let remDeg (k : ℕ) : ℕ := ((List.range (ctx.n₀ - k)).map fun j => (incNbrList ctx.H (k + j)).length).sum
    have hremDeg0 : remDeg 0 = 2 * ctx.m₀ := by
      have hsum : ∀ m, ((List.range m).map fun j => (incNbrList ctx.H j).length).sum =
          start (incNbrList ctx.H) m := fun m => by
        induction m with
        | zero => simp [start]
        | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, start_succ]; simp
      simp only [remDeg, Nat.sub_zero, Nat.zero_add, hsum ctx.n₀]
      have := start_incNbrList_eq ctx.hValid; dsimp [FolioApexCompCtx.n₀, FolioApexCompCtx.m₀] at *; wr_omega
    have hqE_le_cap : ∀ k ≤ ctx.n₀, (qE_pre k).length ≤ capE := fun k hk => by
      have h1 : (qE_pre k).length ≤ (qEdgesExp ctx.H exposed).length := by
        have hsp : List.range ctx.n₀ = List.range k ++ (List.range (ctx.n₀ - k)).map (k + ·) := by
          have h := List.range_add (n := k) (m := ctx.n₀ - k)
          rwa [Nat.add_sub_of_le hk] at h
        have h2 := congrArg (fun l => (l.flatMap fun u => qEdgesVert ctx.H exposed u).length) hsp
        rw [List.flatMap_append, List.length_append] at h2
        dsimp only [qE_pre, qEdgesExp, FolioApexCompCtx.n₀] at h2 ⊢
        wr_omega
      have h2 := folioApexQuotGraph_m_le (ctx := ctx) (exposed := exposed) (hasY := hasY)
      change (qEdgesExp ctx.H exposed ++ qEdgesY ctx.n₀ exposed hasY).length ≤ capE at h2
      rw [List.length_append] at h2; wr_omega
    have hbuf0 : Assn.free (qAddr + 2) (2 * capE) =
        Assn.list (qAddr + 2) (edgeCells (qE_pre 0) ++ List.replicate (2 * capE - 2 * (qE_pre 0).length) 0) := by
      simp [Assn.free, qE_pre, edgeCells]
    rw [hbuf0]
    sep_for (fun u (tmp : ℕ × ℕ) =>
      ⟨[oS, nbS, inXP, expP, hasYP, origVP, ctx.n₀, ctx.m₀, h, newIdP, vlAddr, qToGAddr, qAddr,
        nExp, u, tmp.1, ix_t, og_t, qAddr + 2, (qE_pre u).length, tmp.2, 0],
        u ≤ ctx.n₀,
        130 * (ctx.n₀ - u) + 95 * remDeg u + 110 * ctx.n₀ + 120,
        [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
         Assn.list inXP ctx.inX, Assn.list expP exposed, Assn.list hasYP hasY, Assn.list origVP origV,
         Assn.free h 2, Assn.list newIdP (qNewIdArr ctx.n₀ exposed),
         Assn.list vlAddr (folioApexQuotVLab ctx exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0),
         Assn.list qToGAddr (folioApexQuotOrigV origV ctx.n₀ exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0),
         Assn.free qAddr 1, Assn.free (qAddr + 1) 1,
         Assn.list (qAddr + 2) (edgeCells (qE_pre u) ++ List.replicate (2 * capE - 2 * (qE_pre u).length) 0),
         Assn.free (qAddr + 2 + 2 * capE) r]⟩)
      with ⟨eu2, iu2⟩
    · have hrem_step : remDeg u = (incNbrList ctx.H u).length + remDeg (u + 1) := by
        unfold remDeg
        rw [show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.range_succ_eq_map,
            List.map_cons, List.map_map, List.sum_cons, Nat.add_zero]
        congr 2; apply List.map_congr_left; intro j _; dsimp; rw [show u + (j + 1) = u + 1 + j by wr_omega]
      have hu_exp : u < exposed.length := by rw [hinv.exposed_len]; exact hhi
      sep_step -- eu := mem[expP + u]
      sep_step -- if eu
      · have hexp1 : exposed.getD u 0 = 1 :=
          (hinv.exposed_bin u hhi).resolve_left (by rw [List.getD_eq_getElem _ 0 hu_exp]; exact hcond)
        have hu_nid : u < (qNewIdArr ctx.n₀ exposed).length := by rw [qNewIdArr_length]; exact hhi
        have hiu_get : (qNewIdArr ctx.n₀ exposed)[u]'hu_nid = qNewId exposed u :=
          qNewIdArr_getElem hhi hexp1
        have hqE_step : qE_pre (u + 1) = qE_pre u ++
            ((incNbrList ctx.H u).filterMap fun v =>
              if u < v ∧ exposed.getD v 0 = 1 then some (qNewId exposed u, qNewId exposed v) else none) := by
          simp only [qE_pre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, qEdgesVert, hexp1, ↓reduceIte]
        have hcap_u : (qE_pre u).length + ((incNbrList ctx.H u).filterMap fun v =>
            if u < v ∧ exposed.getD v 0 = 1 then some (qNewId exposed u, qNewId exposed v) else none).length ≤ capE := by
          have := hqE_le_cap (u + 1) (by wr_omega)
          rw [hqE_step, List.length_append] at this; exact this
        have hHval : ctx.H.IsValid := ctx.hValid
        have hexpLenH : exposed.length = ctx.H.n := hinv.exposed_len
        have hexpBinH : ∀ v < ctx.H.n, exposed.getD v 0 = 0 ∨ exposed.getD v 0 = 1 := hinv.exposed_bin
        sep_step -- seq_assoc
        sep_step -- iu := mem[newIdP + u]
        rw [hiu_get] at hiu; subst hiu
        sep_apply (show Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) = Assn.adj oS nbS ctx.H.n (incNbrList ctx.H) from rfl)
        have hoS_H : oS + ctx.H.n + 1 < 2 ^ w := by change oS + ctx.n₀ + 1 < 2 ^ w; wr_omega
        have hnbS_H : nbS + start (incNbrList ctx.H) ctx.H.n < 2 ^ w := by
          change nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w; wr_omega
        have hexpP_H : expP + ctx.H.n < 2 ^ w := by change expP + ctx.n₀ < 2 ^ w; wr_omega
        have hnewIdP_H : newIdP + ctx.H.n < 2 ^ w := by change newIdP + ctx.n₀ < 2 ^ w; wr_omega
        sep_step from (⟨ctx.H, exposed, u, qE_pre u, capE⟩ : FolioApexExtQVertArg)
        sep_apply (show Assn.adj oS nbS ctx.H.n (incNbrList ctx.H) = Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) from rfl)
        subst hcnt
        rw [← hqE_step]
        sep_run
      · have hexp0 : exposed.getD u 0 ≠ 1 := by rw [List.getD_eq_getElem _ 0 hu_exp]; wr_omega
        have hqE_step : qE_pre (u + 1) = qE_pre u := by
          simp only [qE_pre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, qEdgesVert, ite_eq_right hexp0]
        rw [← hqE_step]
        sep_run
    · -- Pass 3: add `(newId[u], nExp)` for `hasY[u] = 1`
      have hqE_fin : qE_pre ctx.n₀ = qEdgesExp ctx.H exposed := rfl
      rw [hqE_fin]
      let qY_pre (k : ℕ) : List (ℕ × ℕ) :=
        (List.range k).filterMap fun u => if hasY.getD u 0 = 1 then some (qNewId exposed u, nExp) else none
      have hqY_le_cap : ∀ k ≤ ctx.n₀, (qEdgesExp ctx.H exposed ++ qY_pre k).length ≤ capE := fun k hk => by
        have h1 : (qY_pre k).length ≤ (qEdgesY ctx.n₀ exposed hasY).length := by
          have hsp : List.range ctx.n₀ = List.range k ++ (List.range (ctx.n₀ - k)).map (k + ·) := by
            have h := List.range_add (n := k) (m := ctx.n₀ - k)
            rwa [Nat.add_sub_of_le hk] at h
          have h2 := congrArg (fun l => (l.filterMap fun u =>
            if hasY.getD u 0 = 1 then some (qNewId exposed u, nExp) else none).length) hsp
          rw [List.filterMap_append, List.length_append] at h2
          dsimp only [qY_pre, qEdgesY, nExp] at h2 ⊢; wr_omega
        have h2 := folioApexQuotGraph_m_le (ctx := ctx) (exposed := exposed) (hasY := hasY)
        change (qEdgesExp ctx.H exposed ++ qEdgesY ctx.n₀ exposed hasY).length ≤ capE at h2
        rw [List.length_append] at h2 ⊢; wr_omega
      have hqY0 : qEdgesExp ctx.H exposed = qEdgesExp ctx.H exposed ++ qY_pre 0 := by simp [qY_pre]
      rw [hqY0]
      sep_for (fun u (tmp : ℕ × ℕ) =>
        let cur := qEdgesExp ctx.H exposed ++ qY_pre u
        ⟨[oS, nbS, inXP, expP, hasYP, origVP, ctx.n₀, ctx.m₀, h, newIdP, vlAddr, qToGAddr, qAddr,
          nExp, u, eu2, ix_t, og_t, qAddr + 2, cur.length, tmp.1, tmp.2],
          u ≤ ctx.n₀,
          95 * (ctx.n₀ - u) + 80,
          [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
           Assn.list inXP ctx.inX, Assn.list expP exposed, Assn.list hasYP hasY, Assn.list origVP origV,
           Assn.free h 2, Assn.list newIdP (qNewIdArr ctx.n₀ exposed),
           Assn.list vlAddr (folioApexQuotVLab ctx exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0),
           Assn.list qToGAddr (folioApexQuotOrigV origV ctx.n₀ exposed ++ List.replicate (ctx.n₀ + 1 - (nExp + 1)) 0),
           Assn.free qAddr 1, Assn.free (qAddr + 1) 1,
           Assn.list (qAddr + 2) (edgeCells cur ++ List.replicate (2 * capE - 2 * cur.length) 0),
           Assn.free (qAddr + 2 + 2 * capE) r]⟩)
        with ⟨iu3, hy3⟩
      · wr_set cur := qEdgesExp ctx.H exposed ++ qY_pre u
        have hu_hy : u < hasY.length := by rw [hinv.hasY_len]; exact hhi
        sep_step -- hy := mem[hasYP + u]
        sep_step -- if hy
        · have hhy1 : hasY.getD u 0 = 1 :=
            (hinv.hasY_bin u hhi).resolve_left (by rw [List.getD_eq_getElem _ 0 hu_hy]; exact hcond)
          have hexp1 : exposed.getD u 0 = 1 := ((hinv.hasY_iff u hhi).mp hhy1).1
          have hu_nid : u < (qNewIdArr ctx.n₀ exposed).length := by rw [qNewIdArr_length]; exact hhi
          have hiu_get : (qNewIdArr ctx.n₀ exposed)[u]'hu_nid = qNewId exposed u :=
            qNewIdArr_getElem hhi hexp1
          have hqY_step : qEdgesExp ctx.H exposed ++ qY_pre (u + 1) = cur ++ [(qNewId exposed u, nExp)] := by
            simp only [qY_pre, cur, List.range_succ, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, hhy1, ↓reduceIte, List.append_assoc]
          have hcur_lt : cur.length < capE := by
            have := hqY_le_cap (u + 1) (by wr_omega)
            rw [hqY_step, List.length_append, List.length_singleton] at this; wr_omega
          have hiu_lt : qNewId exposed u < 2 ^ w := by
            have := qNewId_lt hhi hexp1; wr_omega
          have hbuf_len : (edgeCells cur ++ List.replicate (2 * capE - 2 * cur.length) 0).length = 2 * capE := by
            rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
          sep_step; sep_step -- seq_assoc + iu := mem[newIdP + u]
          rw [hiu_get] at hiu; subst hiu
          sep_step; sep_step -- seq_assoc + mem[...] := iu
          sep_step; sep_step -- seq_assoc + mem[...] := nExp
          sep_step -- cnt := cnt + 1
          subst hcnt
          have hbuf_upd :
              ((edgeCells cur ++ List.replicate (2 * capE - 2 * cur.length) 0).set
                (cur.length + cur.length) (qNewId exposed u)).set (cur.length + cur.length + 1) nExp =
              edgeCells (cur ++ [(qNewId exposed u, nExp)]) ++
                List.replicate (2 * capE - 2 * (cur ++ [(qNewId exposed u, nExp)]).length) 0 := by
            have hlen_ec : (edgeCells cur).length = cur.length + cur.length := length_edgeCells cur
            have hset := list_set_pad_two (edgeCells cur) (2 * capE - 2 * cur.length) (qNewId exposed u) nExp (by wr_omega)
            rw [hlen_ec] at hset
            rw [hset]; conv_rhs => rw [edgeCells_append', edgeCells_singleton']
            simp only [List.length_append, List.length_singleton, List.append_assoc,
              show 2 * capE - 2 * cur.length - 2 = 2 * capE - 2 * (cur.length + 1) by wr_omega]
          rw [hbuf_upd, ← hqY_step,
              show cur.length + 1 = (qEdgesExp ctx.H exposed ++ qY_pre (u + 1)).length by rw [hqY_step]; simp]
          sep_run
        · have hhy0 : hasY.getD u 0 ≠ 1 := by rw [List.getD_eq_getElem _ 0 hu_hy]; wr_omega
          have hqY_step : qEdgesExp ctx.H exposed ++ qY_pre (u + 1) = cur := by
            simp only [qY_pre, cur, List.range_succ, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, ite_eq_right hhy0, List.append_nil]
          rw [← hqY_step]
          sep_run
      · -- Final stores: `Q.n, Q.m, h[0], h[1]`
        wr_set Q := folioApexQuotGraph ctx exposed hasY
        have hE_fin : qEdgesExp ctx.H exposed ++ qY_pre ctx.n₀ = Q.edges := rfl
        rw [hE_fin]
        sep_apply Assn.free_add' h 1 1
        sep_step -- mem[qAddr] := nExp + 1
        sep_step -- mem[qAddr + 1] := cnt
        sep_step -- mem[h] := nExp
        sep_step -- mem[h + 1] := cnt
        have hmQ_le : Q.m ≤ capE := folioApexQuotGraph_m_le
        have hQ_enc : Q.encode.length = 2 + 2 * Q.m := graph_encode_length Q
        sep_apply Assn.list_le_block (qNewIdArr_length ctx.n₀ exposed)
        sep_apply list_pad_split' vlAddr (folioApexQuotVLab ctx exposed) (ctx.n₀ + 1 - (nExp + 1))
        sep_apply list_pad_split' qToGAddr (folioApexQuotOrigV origV ctx.n₀ exposed) (ctx.n₀ + 1 - (nExp + 1))
        sep_apply list_pad_split' (qAddr + 2) (edgeCells Q.edges) (2 * capE - 2 * Q.edges.length)
        have hpt1 : Assn.list qAddr ((List.replicate 1 0).set 0 (nExp + 1)) = (qAddr ↦ Q.n) := by simp [Assn.list, Q, folioApexQuotGraph, nExp]
        have hpt2 : Assn.list (qAddr + 1) ((List.replicate 1 0).set 0 Q.edges.length) = (qAddr + 1 ↦ Q.m) := by simp [Assn.list, Graph.m]
        have hpt3 : Assn.list h ((List.replicate 1 0).set 0 nExp) = (h ↦ nExp) := by simp [Assn.list]
        have hpt4 : Assn.list (h + 1) ((List.replicate 1 0).set 0 Q.edges.length) = (h + 1 ↦ Q.m) := by simp [Assn.list, Graph.m]
        rw [hpt1, hpt2, hpt3, hpt4]
        sep_apply (graph_encode_split' Q qAddr).symm
        have hvl_l : (folioApexQuotVLab ctx exposed).length = nExp + 1 := by simp [folioApexQuotVLab, nExp]
        have hog_l : (folioApexQuotOrigV origV ctx.n₀ exposed).length = nExp + 1 := by simp [folioApexQuotOrigV, nExp]
        have hq_tail : Assn.block (qAddr + 2 + (edgeCells Q.edges).length) (2 * capE - 2 * Q.edges.length) =
            Assn.block (qAddr + Q.encode.length) (2 + 2 * capE - Q.encode.length) := by
          rw [length_edgeCells, hQ_enc]; unfold Graph.m; congr 1 <;> wr_omega
        have hret_eq : qAddr + 2 + 2 * capE = h + folioApexExtractQuotSpace ctx.n₀ ctx.m₀ := by
          dsimp [qAddr, qToGAddr, vlAddr, newIdP, capE]; unfold folioApexExtractQuotSpace; wr_omega
        have hret_eq2 : qAddr + 2 + ctx.m₀ + ctx.m₀ + ctx.n₀ + ctx.n₀ = h + folioApexExtractQuotSpace ctx.n₀ ctx.m₀ := by
          dsimp [qAddr, qToGAddr, vlAddr, newIdP]; unfold folioApexExtractQuotSpace; wr_omega
        rw [hvl_l, hog_l, hq_tail, hret_eq]
        sep_run

/-! ### Verification of `folioApexUnpackTd` -/

set_option maxHeartbeats 1000000 in
theorem folioApexUnpackTd_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexUnpackTd) :
    Meets w prog f (folioApexUnpackTdSpec w) := by
  sep_enter ⟨D, r⟩ with hencF hhF hw1
  wr_set L := D.encode.length
  have hL_eq : L = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := treeDecomp_encode_length' D
  have hL_ge : 2 ≤ L := by wr_omega
  have hDk_lt : D.k + 1 ≤ L := by wr_omega
  have hbag_le : bagTotalSize D ≤ L := by wr_omega
  have hte_le : 2 * D.treeEdges.length ≤ L := by wr_omega
  have hsp_eq : folioApexUnpackTdSpace L = 4 + L + L + L := by unfold folioApexUnpackTdSpace; wr_omega
  rw [show folioApexUnpackTdSpace L + r = 4 + (L + (L + (L + r))) by wr_omega]
  sep_apply Assn.free_add' h 4 (L + (L + (L + r)))
  sep_apply Assn.free_add' (h + 4) L (L + (L + r))
  sep_apply Assn.free_add' (h + 4 + L) L (L + r)
  sep_apply Assn.free_add' (h + 4 + L + L) L r
  wr_set boAddr := h + 4
  wr_set beAddr := boAddr + L
  wr_set teAddr := beAddr + L
  have h0_lt : 0 < L := by wr_omega
  have hget0 : D.encode[0]'h0_lt = D.k := by rfl
  sep_step -- kBags := mem[encAddr]
  rw [hget0] at hkBags; subst hkBags
  sep_step; sep_step; sep_step; sep_step; sep_step
  let boP (t : ℕ) := (List.range t).map (fun i => ((D.bags.take i).map List.length).sum) ++
    List.replicate (L - t) 0
  let beP (t : ℕ) := (D.bags.take t).flatten ++
    List.replicate (L - ((D.bags.take t).map List.length).sum) 0
  have hpos_le : ∀ t ≤ D.k, 1 + ((D.bags.take t).flatMap encList).length ≤ (encLists D.bags).length := fun t ht => by
    unfold TreeDecomp.k at ht
    rw [encLists_length', flatMap_encList_length', List.length_take_of_le ht]
    have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
    simp only [List.map_append, List.sum_append] at hsp; wr_omega
  have hoff_le : ∀ t ≤ D.k, ((D.bags.take t).map List.length).sum ≤ bagTotalSize D := fun t _ => by
    have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
    simp only [List.map_append, List.sum_append] at hsp; unfold bagTotalSize; wr_omega
  have hbo0 : Assn.free boAddr L = Assn.list boAddr (boP 0) := by simp [Assn.free, boP]
  have hbe0 : Assn.free beAddr L = Assn.list beAddr (beP 0) := by simp [Assn.free, beP]
  rw [hbo0, hbe0]
  sep_for (fun t (tmp : ℕ × ℕ × ℕ) =>
    let posT := 1 + ((D.bags.take t).flatMap encList).length
    let offT := ((D.bags.take t).map List.length).sum
    ⟨[encAddr, L, h, D.k, boAddr, beAddr, teAddr, posT, offT, t, tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0],
      t ≤ D.k,
      110 * (L - posT) + 90,
      [Assn.list encAddr D.encode, Assn.free h 4,
       Assn.list boAddr (boP t), Assn.list beAddr (beP t),
       Assn.free teAddr L, Assn.free (teAddr + L) r]⟩)
    with ⟨bl_t, i_t, x_t⟩
  · wr_set posT := 1 + ((D.bags.take t).flatMap encList).length
    wr_set offT := ((D.bags.take t).map List.length).sum
    have ht_lt : t < D.bags.length := hhi
    wr_set bt := D.bags[t]'ht_lt
    have hpos_bound : posT + 1 + bt.length ≤ (encLists D.bags).length := by
      have h1 := hpos_le (t + 1) (by wr_omega)
      have h2 : (D.bags.take (t + 1)).flatMap encList = (D.bags.take t).flatMap encList ++ (bt.length :: bt) := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.flatMap_append, List.flatMap_singleton]; rfl
      rw [h2, List.length_append, List.length_cons] at h1; dsimp [posT]; wr_omega
    have hoff_bound : offT + bt.length ≤ bagTotalSize D := by
      have h1 := hoff_le (t + 1) (by wr_omega)
      rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.sum_append] at h1
      simp only [List.map_singleton, List.sum_singleton] at h1; dsimp [offT]; wr_omega
    have hbo_len : (boP t).length = L := by simp [boP]; wr_omega
    have hbo_step : (boP t).set t offT = boP (t + 1) := by
      have hlen1 : ((List.range t).map fun i => ((D.bags.take i).map List.length).sum).length = t := by simp
      have hset := list_set_pad_one ((List.range t).map fun i => ((D.bags.take i).map List.length).sum) (L - t) offT (by wr_omega)
      rw [hlen1] at hset
      unfold boP; rw [hset, List.range_succ, List.map_append, List.map_singleton]; rfl
    have hpos_lt : posT < D.encode.length := by
      have hL' : D.encode.length = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := hL_eq
      have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega
    have hbl_get : D.encode[posT]'hpos_lt = bt.length := by
      exact encLists_get_len D.bags (encPairs D.treeEdges) ht_lt
    sep_step -- mem[boAddr + t] := off
    rw [hbo_step]
    sep_step -- blen := mem[encAddr + pos]
    rw [hbl_get] at hblen; subst hblen
    sep_step -- pos := pos + 1
    let beIn (i : ℕ) := (D.bags.take t).flatten ++ bt.take i ++
      List.replicate (L - (offT + i)) 0
    have hbe_in0 : beP t = beIn 0 := by simp [beP, beIn, offT]
    rw [hbe_in0]
    sep_for (fun i (xv : ℕ) =>
      ⟨[encAddr, L, h, D.k, boAddr, beAddr, teAddr, posT + 1 + i, offT + i, t, bt.length, i, xv, 0, 0, 0],
        i ≤ bt.length,
        70 * (bt.length - i) + 110 * (L - (posT + 1 + bt.length)) + 105,
        [Assn.list encAddr D.encode, Assn.free h 4,
         Assn.list boAddr (boP (t + 1)), Assn.list beAddr (beIn i),
         Assn.free teAddr L, Assn.free (teAddr + L) r]⟩)
      with xv
    · have hpos_el_lt : posT + 1 + i < D.encode.length := by
        have hL' : D.encode.length = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := hL_eq
        have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega
      have hget_el : D.encode[posT + 1 + i]'hpos_el_lt = bt[i]'hhi_1 :=
        encLists_get_elem D.bags (encPairs D.treeEdges) ht_lt hhi_1
      have hbeIn_len : (beIn i).length = L := by
        simp only [beIn, List.length_append, List.length_flatten, List.length_take_of_le (by wr_omega : i ≤ bt.length),
          List.length_replicate]; dsimp [offT]; wr_omega
      have hbeIn_step : (beIn i).set (offT + i) (bt[i]'hhi_1) = beIn (i + 1) := by
        have hlen1 : ((D.bags.take t).flatten ++ bt.take i).length = offT + i := by
          rw [List.length_append, List.length_flatten, List.length_take_of_le (by wr_omega)]
        have hset := list_set_pad_one ((D.bags.take t).flatten ++ bt.take i) (L - (offT + i)) (bt[i]'hhi_1) (by wr_omega)
        rw [hlen1] at hset
        unfold beIn
        rw [hset, List.append_assoc ((D.bags.take t).flatten),
            ← List.take_succ_eq_append_getElem hhi_1,
            show L - (offT + i) - 1 = L - (offT + (i + 1)) by wr_omega]
      sep_step -- x := mem[encAddr + pos]
      rw [hget_el] at hx; subst hx
      sep_step -- mem[beAddr + off] := x
      rw [hbeIn_step]
      sep_step; sep_step
    · have hpos_next : posT + 1 + bt.length = 1 + ((D.bags.take (t + 1)).flatMap encList).length := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.flatMap_append, List.flatMap_singleton]
        simp only [encList, List.length_append, List.length_cons]
        dsimp only [posT, bt]; wr_omega
      have hoff_next : offT + bt.length = ((D.bags.take (t + 1)).map List.length).sum := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.sum_append]
        simp [offT, bt]
      have hbe_fin : beIn bt.length = beP (t + 1) := by
        simp only [beIn, beP, List.take_length, hoff_next]
        rw [List.take_succ_eq_append_getElem ht_lt, List.flatten_append, List.flatten_singleton]
      rw [hpos_next, hoff_next, hbe_fin]
      sep_step
  · -- After outer bag loop
    have hpos_end : 1 + ((D.bags.take D.k).flatMap encList).length = (encLists D.bags).length := by
      unfold TreeDecomp.k; rw [List.take_length]; unfold encLists; simp; wr_omega
    have hoff_end : ((D.bags.take D.k).map List.length).sum = bagTotalSize D := by
      unfold TreeDecomp.k; rw [List.take_length]; rfl
    rw [hpos_end, hoff_end]
    have hbo_fin : (boP D.k).set D.k (bagTotalSize D) = bagOffsets D ++ List.replicate (L - (D.k + 1)) 0 := by
      have hlen1 : ((List.range D.k).map fun i => ((D.bags.take i).map List.length).sum).length = D.k := by simp
      have hset := list_set_pad_one ((List.range D.k).map fun i => ((D.bags.take i).map List.length).sum) (L - D.k) (bagTotalSize D) (by wr_omega)
      rw [hlen1] at hset
      unfold boP bagOffsets
      rw [hset, List.range_succ, List.map_append, List.map_singleton]
      congr 1; congr 1
      simp only [List.singleton_inj]
      unfold TreeDecomp.k bagTotalSize; rw [List.take_length]
    have hbo_len : (boP D.k).length = L := by simp [boP]; wr_omega
    have hbe_fin : beP D.k = D.bags.flatten ++ List.replicate (L - bagTotalSize D) 0 := by
      unfold beP TreeDecomp.k; rw [List.take_length]; rfl
    rw [hbe_fin]
    sep_step -- mem[boAddr + kBags] := off
    rw [hbo_fin]
    have hmT_lt : (encLists D.bags).length < D.encode.length := by
      have hL' : D.encode.length = L := rfl; rw [hL', hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
    have hmT_get : D.encode[(encLists D.bags).length]'hmT_lt =
        D.treeEdges.length := encode_get_treeEdges_len' D
    sep_step -- mT := mem[encAddr + pos]
    rw [hmT_get] at hmT; subst hmT
    sep_step -- pos := pos + 1
    sep_step -- mT2 := mT + mT
    subst hmT2
    let teP (j : ℕ) := (edgeCells D.treeEdges).take j ++ List.replicate (L - j) 0
    have hte0 : Assn.free teAddr L = Assn.list teAddr (teP 0) := by simp [Assn.free, teP]
    rw [hte0]
    have hL_diff : L - (encLists D.bags).length = 1 + 2 * D.treeEdges.length := by
      rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
    sep_for (fun j (xv : ℕ) =>
      ⟨[encAddr, L, h, D.k, boAddr, beAddr, teAddr, (encLists D.bags).length + 1 + j, bagTotalSize D,
        D.k, bl_t, i_t, xv, D.treeEdges.length, D.treeEdges.length + D.treeEdges.length, j],
        j ≤ D.treeEdges.length + D.treeEdges.length,
        70 * (D.treeEdges.length + D.treeEdges.length - j) + 60,
        [Assn.list encAddr D.encode, Assn.free h 4,
         Assn.list boAddr (bagOffsets D ++ List.replicate (L - (D.k + 1)) 0),
         Assn.list beAddr (D.bags.flatten ++ List.replicate (L - bagTotalSize D) 0),
         Assn.list teAddr (teP j), Assn.free (teAddr + L) r]⟩)
      with xv
    · have hj2 : j < 2 * D.treeEdges.length := by wr_omega
      have hj_ec : j ≤ (edgeCells D.treeEdges).length := by rw [length_edgeCells]; wr_omega
      have hte_pos_lt : (encLists D.bags).length + 1 + j < D.encode.length := by
        have hL' : D.encode.length = L := rfl; rw [hL', hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
      have hget_te : D.encode[(encLists D.bags).length + 1 + j]'hte_pos_lt =
          (edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega) := encode_get_treeEdges_cell' D hj2
      have hte_len : (teP j).length = L := by
        simp only [teP, List.length_append, List.length_take_of_le hj_ec, List.length_replicate]; wr_omega
      have hte_step : (teP j).set j ((edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega)) = teP (j + 1) := by
        have hlen1 : ((edgeCells D.treeEdges).take j).length = j := List.length_take_of_le hj_ec
        have hset := list_set_pad_one ((edgeCells D.treeEdges).take j) (L - j) ((edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega)) (by wr_omega)
        rw [hlen1] at hset
        unfold teP
        rw [hset, ← List.take_succ_eq_append_getElem (by rw [length_edgeCells]; wr_omega),
            show L - j - 1 = L - (j + 1) by wr_omega]
      sep_step -- x := mem[encAddr + pos]
      rw [hget_te] at hx; subst hx
      sep_step -- mem[teAddr + j] := x
      rw [hte_step]
      sep_step
    · have hte_fin : teP (D.treeEdges.length + D.treeEdges.length) =
          edgeCells D.treeEdges ++ List.replicate (L - 2 * D.treeEdges.length) 0 := by
        have heq_ec : D.treeEdges.length + D.treeEdges.length = (edgeCells D.treeEdges).length := (length_edgeCells D.treeEdges).symm
        unfold teP; rw [heq_ec, List.take_length, length_edgeCells]; congr 2; wr_omega
      rw [hte_fin]
      have hhdr_sp : Assn.free h 4 = (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) := by
        simp [Assn.free, Assn.list, mul_assoc]
      sep_apply hhdr_sp
      sep_step; sep_step; sep_step; sep_step
      sep_apply list_pad_split' boAddr (bagOffsets D) (L - (D.k + 1))
      sep_apply list_pad_split' beAddr D.bags.flatten (L - bagTotalSize D)
      sep_apply list_pad_split' teAddr (edgeCells D.treeEdges) (L - 2 * D.treeEdges.length)
      have hte_end : teAddr + L = h + folioApexUnpackTdSpace D.encode.length := by
        dsimp [teAddr, beAddr, boAddr, L]; unfold folioApexUnpackTdSpace; wr_omega
      rw [length_bagOffsets, length_flatten_bags, length_edgeCells,
          show D.treeEdges.length + D.treeEdges.length = 2 * D.treeEdges.length by wr_omega,
          hte_end]
      sep_run

/-! ### Verification of `folioApexUnpackWitness` -/

theorem folioApexUnpackWitness_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexUnpackWitness) :
    Meets w prog f (folioApexUnpackWitnessSpec w) := by
  sep_enter ⟨vLists, rest, remV⟩ with hw1 hwitF hboF hbvF
  wr_set N := vLists.length
  let B (b : ℕ) := vLists.getD b []
  have hstart_eq : ∀ k ≤ N, start B k = ((vLists.take k).map List.length).sum := fun k => by
    induction k with
    | zero => intro _; simp [start]
    | succ k ih =>
      intro hk
      rw [start_succ, ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega : k < vLists.length),
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          show B k = vLists[k]'(by wr_omega) from List.getD_eq_getElem _ _ (by wr_omega)]
  have htargets_eq : ∀ k ≤ N, targets k B = (vLists.take k).flatten := fun k => by
    induction k with
    | zero => intro _; simp [targets]
    | succ k ih =>
      intro hk
      rw [targets_succ, ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega : k < vLists.length),
          List.flatten_append, List.flatten_singleton,
          show B k = vLists[k]'(by wr_omega) from List.getD_eq_getElem _ _ (by wr_omega)]
  sep_apply Assn.free_add' bVerts (start B N) remV
  sep_step; sep_step
  let offP (k : ℕ) := (List.range k).map (start B) ++ List.replicate (N + 1 - k) 0
  let bvP (k : ℕ) := targets k B ++ List.replicate (start B N - start B k) 0
  have hoff0 : Assn.free bOff (N + 1) = Assn.list bOff (offP 0) := by simp [Assn.free, offP]
  have hbv0 : Assn.free bVerts (start B N) = Assn.list bVerts (bvP 0) := by simp [Assn.free, bvP, targets, start]
  rw [hoff0, hbv0]
  have hB0 : start B 0 = 0 := rfl
  have hBN : start B N = start (fun b => vLists.getD b []) N := rfl
  sep_for (fun b (tmp : ℕ × ℕ × ℕ) =>
    let posB := 1 + ((vLists.take b).flatMap encList).length
    ⟨[witAddr, N, bOff, bVerts, posB, start B b, b, tmp.1, tmp.2.1, tmp.2.2],
      b ≤ N,
      60 * (N - b) + 60 * (start B N - start B b) + 35,
      [Assn.list witAddr (encLists vLists ++ rest),
       Assn.list bOff (offP b), Assn.list bVerts (bvP b),
       Assn.free (bVerts + start B N) remV]⟩)
    with ⟨len_t, j_t, x_t⟩
  · wr_set posB := 1 + ((vLists.take b).flatMap encList).length
    have hb_lt : b < vLists.length := hhi
    wr_set vb := vLists[b]'hb_lt
    have hBb : B b = vb := List.getD_eq_getElem _ _ hb_lt
    have hsb_le : start B b + vb.length ≤ start B N := by
      rw [← hBb, ← start_succ]; exact start_mono B (by wr_omega)
    have hoff_len : (offP b).length = N + 1 := by simp [offP]; wr_omega
    have hoff_step : (offP b).set b (start B b) = offP (b + 1) := by
      have hlen1 : ((List.range b).map (start B)).length = b := by simp
      have hset := list_set_pad_one ((List.range b).map (start B)) (N + 1 - b) (start B b) (by wr_omega)
      rw [hlen1] at hset
      unfold offP; rw [hset, List.range_succ, List.map_append, List.map_singleton]; rfl
    have hposB_lt : posB < (encLists vLists ++ rest).length := by
      dsimp only [posB]
      rw [List.length_append, encLists_length', flatMap_encList_length', List.length_take_of_le (by wr_omega)]
      have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop b vLists)
      simp only [List.map_append, List.sum_append] at hsp; wr_omega
    have hlen_get : (encLists vLists ++ rest)[posB]'hposB_lt = vb.length :=
      encLists_get_len vLists rest hb_lt
    sep_step -- mem[bOff + b] := off
    rw [hoff_step]
    sep_step -- len := mem[witAddr + pos]
    rw [hlen_get] at hlen; subst hlen
    sep_step -- pos := pos + 1
    let bvIn (j : ℕ) := targets b B ++ vb.take j ++ List.replicate (start B N - (start B b + j)) 0
    have hbv_in0 : bvP b = bvIn 0 := by simp [bvP, bvIn]
    rw [hbv_in0]
    sep_for (fun j (xv : ℕ) =>
      ⟨[witAddr, N, bOff, bVerts, posB + 1 + j, start B b + j, b, vb.length, j, xv],
        j ≤ vb.length,
        50 * (vb.length - j) + 60 * (N - (b + 1)) + 60 * (start B N - (start B b + vb.length)) + 40,
        [Assn.list witAddr (encLists vLists ++ rest),
         Assn.list bOff (offP (b + 1)), Assn.list bVerts (bvIn j),
         Assn.free (bVerts + start B N) remV]⟩)
      with xv
    · have hpos_el_lt : posB + 1 + j < (encLists vLists ++ rest).length := by
        dsimp only [posB]
        rw [List.length_append, encLists_length', flatMap_encList_length', List.length_take_of_le (by wr_omega)]
        have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop b vLists)
        rw [List.drop_eq_getElem_cons hb_lt] at hsp
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsp
        dsimp only [vb] at hhi_1; wr_omega
      have hget_el : (encLists vLists ++ rest)[posB + 1 + j]'hpos_el_lt =
          vb[j]'hhi_1 := encLists_get_elem vLists rest hb_lt hhi_1
      have hj_le_vb : j ≤ vb.length := Nat.le_of_lt hhi_1
      have hbvIn_len : (bvIn j).length = start B N := by
        simp only [bvIn, List.length_append, length_targets, List.length_take_of_le hj_le_vb,
          List.length_replicate]; wr_omega
      have hbvIn_step : (bvIn j).set (start B b + j) (vb[j]'hhi_1) = bvIn (j + 1) := by
        have hlen1 : (targets b B ++ vb.take j).length = start B b + j := by
          rw [List.length_append, length_targets, List.length_take_of_le hj_le_vb]
        have hset := list_set_pad_one (targets b B ++ vb.take j) (start B N - (start B b + j)) (vb[j]'hhi_1) (by wr_omega)
        rw [hlen1] at hset
        unfold bvIn
        rw [hset, List.append_assoc (targets b B),
            ← List.take_succ_eq_append_getElem hhi_1,
            show start B N - (start B b + j) - 1 = start B N - (start B b + (j + 1)) by wr_omega]
      have hsb_w : start B b + j + 1 < 2 ^ w := by dsimp only [B] at hsb_le ⊢; wr_omega
      sep_step -- x := mem[witAddr + pos]
      rw [hget_el] at hx; subst hx
      sep_step -- mem[bVerts + off] := x
      rw [hbvIn_step]
      sep_step; sep_step
    · have hpos_next : posB + 1 + vb.length = 1 + ((vLists.take (b + 1)).flatMap encList).length := by
        rw [List.take_succ_eq_append_getElem hb_lt, List.flatMap_append, List.flatMap_singleton]
        simp only [encList, List.length_append, List.length_cons]
        dsimp only [posB, vb]; wr_omega
      have hsb_next : start B b + vb.length = start B (b + 1) := by rw [start_succ, hBb]
      have hbv_fin : bvIn vb.length = bvP (b + 1) := by
        simp only [bvIn, bvP, List.take_length, hsb_next, targets_succ, hBb]
      rw [hpos_next, hsb_next, hbv_fin]
      sep_step
  · have hoff_len : (offP N).length = N + 1 := by simp [offP]
    have hoff_fin : (offP N).set N (start B N) = offsets N B := by
      have hlen1 : ((List.range N).map (start B)).length = N := by simp
      have hset := list_set_pad_one ((List.range N).map (start B)) 1 (start B N) (by wr_omega)
      rw [hlen1] at hset
      unfold offP offsets
      rw [show N + 1 - N = 1 by wr_omega, hset, List.range_succ, List.map_append, List.map_singleton]
      simp
    have hbv_fin : bvP N = targets N B := by simp [bvP]
    rw [hbv_fin]
    sep_step -- mem[bOff + N] := off
    rw [hoff_fin]
    sep_apply adj_eq bOff bVerts N B
    sep_run

/-! ### Verification of `folioApexBuildSuffixU` -/

theorem folioApexBuildSuffixU_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexBuildSuffixU) :
    Meets w prog f (folioApexBuildSuffixUSpec w) := by
  sep_enter ⟨n₀, expOrd, origV, t⟩ with hw1 ht hcn horigLen hexpLt hexpF horigF huF
  sep_step -- len := c - t
  subst hlen
  let uP (i : ℕ) := ((expOrd.drop t).take i).map (fun v => origV.getD v 0) ++
    List.replicate (expOrd.length - t - i) 0
  have hu0 : Assn.free uDst (expOrd.length - t) = Assn.list uDst (uP 0) := by simp [Assn.free, uP]
  rw [hu0]
  sep_for (fun i (tmp : ℕ × ℕ) =>
    ⟨[expOrdP, origVP, t, expOrd.length, uDst, expOrd.length - t, i, tmp.1, tmp.2],
      i ≤ expOrd.length - t,
      45 * (expOrd.length - t - i) + 15,
      [Assn.list expOrdP (padList n₀ expOrd), Assn.list origVP origV, Assn.list uDst (uP i)]⟩)
    with ⟨vt, gt⟩
  · have hti_lt : t + i < expOrd.length := by wr_omega
    have hti_pad : t + i < (padList n₀ expOrd).length := by rw [length_padList hcn]; wr_omega
    have hget_e : (padList n₀ expOrd)[t + i]'hti_pad = expOrd[t + i]'hti_lt := by
      unfold padList; exact List.getElem_append_left hti_lt
    have hv_lt : expOrd[t + i]'hti_lt < n₀ := hexpLt _ (List.getElem_mem hti_lt)
    have hget_g : origV[expOrd[t + i]'hti_lt]'(by rw [horigLen]; exact hv_lt) =
        origV.getD (expOrd[t + i]'hti_lt) 0 := (List.getD_eq_getElem _ _ _).symm
    have hi_le_drop : i ≤ (expOrd.drop t).length := by rw [List.length_drop]; wr_omega
    have hi_lt_drop : i < (expOrd.drop t).length := by rw [List.length_drop]; wr_omega
    have hu_len : (uP i).length = expOrd.length - t := by
      simp only [uP, List.length_append, List.length_map,
        List.length_take_of_le hi_le_drop, List.length_replicate]; wr_omega
    have hu_step : (uP i).set i (origV.getD (expOrd[t + i]'hti_lt) 0) = uP (i + 1) := by
      have hlen1 : (((expOrd.drop t).take i).map fun v => origV.getD v 0).length = i := by
        rw [List.length_map, List.length_take_of_le hi_le_drop]
      have hdrop_get : (expOrd.drop t)[i]'hi_lt_drop = expOrd[t + i]'hti_lt :=
        List.getElem_drop
      have hset := list_set_pad_one (((expOrd.drop t).take i).map fun v => origV.getD v 0)
        (expOrd.length - t - i) (origV.getD (expOrd[t + i]'hti_lt) 0) (by wr_omega)
      rw [hlen1] at hset
      unfold uP
      rw [hset]
      have htake_s : ((expOrd.drop t).take (i + 1)).map (fun v => origV.getD v 0) =
          ((expOrd.drop t).take i).map (fun v => origV.getD v 0) ++ [origV.getD (expOrd[t + i]'hti_lt) 0] := by
        rw [List.take_succ_eq_append_getElem hi_lt_drop,
            List.map_append, List.map_singleton, hdrop_get]
      rw [← htake_s, show expOrd.length - t - i - 1 = expOrd.length - t - (i + 1) by wr_omega]
    sep_step -- v := mem[expOrdP + t + i]
    rw [hget_e] at hv; subst hv
    sep_step -- g := mem[origVP + v]
    rw [hget_g] at hg; subst hg
    sep_step -- mem[uDst + i] := g
  · have hu_fin : uP (expOrd.length - t) = (expOrd.drop t).map fun v => origV.getD v 0 := by
      simp [uP]
    rw [hu_fin]
    sep_run

/-! ### Verification of `folioApexExtractCompVert` and `folioApexExtractCompRes` -/

private lemma cKeepArr_length (n₀ : ℕ) (alive inX : List ℕ) : (cKeepArr n₀ alive inX).length = n₀ := by
  simp [cKeepArr]

private lemma cNewIdArr_length (n₀ : ℕ) (alive inX : List ℕ) : (cNewIdArr n₀ alive inX).length = n₀ := by
  simp [cNewIdArr]

theorem folioApexExtractCompVert_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexExtractCompVert) :
    Meets w prog f (folioApexExtractCompVertSpec w) := by
  sep_enter arg with h10 hVal hu hcap hoS hnbS hkeepP hnewIdP hfEdgesP
  wr_set nbrs := incNbrList arg.H arg.u
  wr_set lo0 := start (incNbrList arg.H) arg.u
  wr_set iu := cNewId arg.alive arg.inX arg.u
  let stepFn (v : ℕ) : Option (ℕ × ℕ) :=
    if arg.u < v ∧ arg.alive.getD v 0 = 1 ∧ arg.inX.getD v 0 = 0 then
      some (iu, cNewId arg.alive arg.inX v)
    else none
  sep_apply (adj_eq oS nbS arg.H.n (incNbrList arg.H)).symm
  have hlo_len := length_offsets arg.H.n (incNbrList arg.H)
  have hnb_len := length_targets arg.H.n (incNbrList arg.H)
  have hO0 : (offsets arg.H.n (incNbrList arg.H))[arg.u]'(by wr_omega) = lo0 := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets arg.H.n (incNbrList arg.H))[arg.u + 1]'(by wr_omega) = lo0 + nbrs.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step; sep_step
  rw [hO0] at hlo; rw [hO1] at hhi; subst hlo hhi
  have hfm_mono : ∀ k ≤ nbrs.length, ((nbrs.take k).filterMap stepFn).length ≤ (nbrs.filterMap stepFn).length := by
    intro k hk
    have hsp := congrArg (fun l => (l.filterMap stepFn).length) (List.take_append_drop k nbrs)
    rw [List.filterMap_append, List.length_append] at hsp; wr_omega
  sep_for (fun idx (tmp : ℕ × ℕ × ℕ) =>
    let cur := arg.pre ++ (nbrs.take (idx - lo0)).filterMap stepFn
    ⟨[oS, nbS, keepP, newIdP, fEdgesP, arg.u, iu, cur.length, lo0, lo0 + nbrs.length, idx,
      tmp.1, tmp.2.1, tmp.2.2],
      lo0 ≤ idx ∧ idx ≤ lo0 + nbrs.length,
      85 * (lo0 + nbrs.length - idx) + 25,
      [Assn.list oS (offsets arg.H.n (incNbrList arg.H)),
       Assn.list nbS (targets arg.H.n (incNbrList arg.H)),
       Assn.list keepP (cKeepArr arg.H.n arg.alive arg.inX),
       Assn.list newIdP (cNewIdArr arg.H.n arg.alive arg.inX),
       Assn.list fEdgesP (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0)]⟩)
    with ⟨vt, kvt, ivt⟩
  · wr_set j := idx - lo0
    have hj_lt : j < nbrs.length := by wr_omega
    have hlo_eq : lo0 + j = idx := by wr_omega
    wr_set vj := nbrs[j]'hj_lt
    have hidx_lt : idx < (targets arg.H.n (incNbrList arg.H)).length := by
      rw [hnb_len]
      have hst := start_mono (incNbrList arg.H) (show arg.u + 1 ≤ arg.H.n by wr_omega)
      rw [start_succ] at hst
      dsimp only [lo0, nbrs] at *; wr_omega
    have hget_nb : (targets arg.H.n (incNbrList arg.H))[idx]'hidx_lt = vj := by
      have h1 := targets_getD (n := arg.H.n) (G := incNbrList arg.H) hu (show j < (incNbrList arg.H arg.u).length from hj_lt)
      rw [← List.getD_eq_getElem _ 0, ← hlo_eq, h1, List.getD_eq_getElem _ _ hj_lt]
    have hvj_lt : vj < arg.H.n := incNbrList_lt hVal (List.getElem_mem hj_lt)
    wr_set cur := arg.pre ++ (nbrs.take j).filterMap stepFn
    have hcap' : arg.pre.length + (nbrs.filterMap stepFn).length ≤ arg.capE := hcap
    have hcur_le : cur.length ≤ arg.capE := by
      simp only [cur, List.length_append]
      have h1 := hfm_mono j (by wr_omega); wr_omega
    have htake : nbrs.take (idx + 1 - lo0) = nbrs.take j ++ [vj] := by
      rw [show idx + 1 - lo0 = j + 1 by wr_omega]; exact List.take_succ_eq_append_getElem hj_lt
    sep_step -- v := mem[nbS + idx]
    rw [hget_nb] at hv; subst hv
    sep_step -- if u < vj
    · have hvj_keep : vj < (cKeepArr arg.H.n arg.alive arg.inX).length := by rw [cKeepArr_length]; exact hvj_lt
      have hkv_get : (cKeepArr arg.H.n arg.alive arg.inX)[vj]'hvj_keep =
          if arg.alive.getD vj 0 = 1 ∧ arg.inX.getD vj 0 = 0 then 1 else 0 := by simp [cKeepArr]
      sep_step -- seq_assoc
      sep_step -- kv := mem[keepP + vj]
      rw [hkv_get] at hkv; subst hkv
      sep_step -- if kv
      · have hkeep1 : arg.alive.getD vj 0 = 1 ∧ arg.inX.getD vj 0 = 0 := by
          by_contra hnot; rw [ite_eq_right hnot] at hcond_1; wr_omega
        have hstep_eq : stepFn vj = some (iu, cNewId arg.alive arg.inX vj) := by
          simp only [stepFn, hcond, hkeep1, and_self, ↓reduceIte]
        have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn =
            cur ++ [(iu, cNewId arg.alive arg.inX vj)] := by
          rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_eq]
          simp [cur, List.append_assoc]
        have hcur_lt_cap : cur.length < arg.capE := by
          have h1 := hfm_mono (j + 1) (by wr_omega)
          have h2 : ((nbrs.take (j + 1)).filterMap stepFn).length =
              ((nbrs.take j).filterMap stepFn).length + 1 := by
            rw [List.take_succ_eq_append_getElem hj_lt, List.filterMap_append, List.filterMap_cons,
                List.filterMap_nil, hstep_eq]; simp
          simp only [cur, List.length_append] at *
          wr_omega
        have hvj_nid : vj < (cNewIdArr arg.H.n arg.alive arg.inX).length := by rw [cNewIdArr_length]; exact hvj_lt
        have hiv_get : (cNewIdArr arg.H.n arg.alive arg.inX)[vj]'hvj_nid =
            cNewId arg.alive arg.inX vj := by
          simp only [cNewIdArr, List.getElem_map, List.getElem_range, ite_eq_left hkeep1]
        have hiu_lt : iu < 2 ^ w := by
          have := List.length_filter_le (fun w => decide (arg.alive.getD w 0 = 1 ∧ arg.inX.getD w 0 = 0)) (List.range arg.u)
          simp only [List.length_range] at this; unfold iu cNewId; wr_omega
        have hiv_lt : cNewId arg.alive arg.inX vj < 2 ^ w := by
          have := List.length_filter_le (fun w => decide (arg.alive.getD w 0 = 1 ∧ arg.inX.getD w 0 = 0)) (List.range vj)
          simp only [List.length_range] at this; unfold cNewId; wr_omega
        have hbuf_len : (edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0).length = 2 * arg.capE := by
          rw [List.length_append, length_edgeCells, List.length_replicate]; wr_omega
        sep_step -- seq_assoc
        sep_step -- iv := mem[newIdP + vj]
        rw [hiv_get] at hiv; subst hiv
        sep_step; sep_step -- seq_assoc + mem[...] := iu
        sep_step; sep_step -- seq_assoc + mem[...] := iv
        sep_step -- cnt := cnt + 1
        subst hcnt
        have hbuf_upd :
            ((edgeCells cur ++ List.replicate (2 * arg.capE - 2 * cur.length) 0).set
              (cur.length + cur.length) iu).set (cur.length + cur.length + 1) (cNewId arg.alive arg.inX vj) =
            edgeCells (cur ++ [(iu, cNewId arg.alive arg.inX vj)]) ++
              List.replicate (2 * arg.capE - 2 * (cur ++ [(iu, cNewId arg.alive arg.inX vj)]).length) 0 := by
          have hlen_ec : (edgeCells cur).length = cur.length + cur.length := length_edgeCells cur
          have hset := list_set_pad_two (edgeCells cur) (2 * arg.capE - 2 * cur.length) iu (cNewId arg.alive arg.inX vj) (by wr_omega)
          rw [hlen_ec] at hset
          rw [hset]; conv_rhs => rw [edgeCells_append', edgeCells_singleton']
          simp only [List.length_append, List.length_singleton, List.append_assoc,
            show 2 * arg.capE - 2 * cur.length - 2 = 2 * arg.capE - 2 * (cur.length + 1) by wr_omega]
        rw [hbuf_upd, ← hcur_next,
            show cur.length + 1 = (arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn).length by rw [hcur_next]; simp]
        sep_run
      · have hkeep0 : ¬ (arg.alive.getD vj 0 = 1 ∧ arg.inX.getD vj 0 = 0) := by
          intro hk; rw [ite_eq_left hk] at hcond_1; wr_omega
        have hstep_none : stepFn vj = none := by unfold stepFn; rw [ite_eq_right (by intro h; exact hkeep0 h.2)]
        have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn = cur := by
          rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_none]; simp [cur]
        rw [hcur_next]; sep_run
    · have hstep_none : stepFn vj = none := by unfold stepFn; rw [ite_eq_right (by wr_omega)]
      have hcur_next : arg.pre ++ (nbrs.take (idx + 1 - lo0)).filterMap stepFn = cur := by
        rw [htake, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hstep_none]; simp [cur]
      rw [hcur_next]; sep_run
  · have hfin : lo0 + nbrs.length - lo0 = nbrs.length := by wr_omega
    rw [hfin, List.take_length]
    sep_apply adj_eq oS nbS arg.H.n (incNbrList arg.H)
    sep_run

set_option maxHeartbeats 1200000 in
theorem folioApexExtractCompRes_meets {w : ℕ} {prog : Program} {f pVert : ℕ}
    {ctx : FolioApexCompCtx} {alive exposed hasY origV : List ℕ} {s : ColoredGraph (ctx.a + 1)}
    (hp : prog.procs[f]? = some (folioApexExtractCompRes pVert))
    (hVert : Meets w prog pVert (folioApexExtractCompVertSpec w)) :
    Meets w prog f (folioApexExtractCompResSpec w ctx alive exposed hasY origV s) := by
  sep_enter ⟨uRem, r⟩ with h10 hinv horigLen horigW hoS hnbS halP hinXP horigVP huDst hhF
  have hsp_eq : folioApexExtractCompSpace ctx.n₀ ctx.m₀ = 2 + ctx.n₀ + ctx.n₀ + 2 + 2 * ctx.m₀ := by
    unfold folioApexExtractCompSpace; wr_omega
  rw [show folioApexExtractCompSpace ctx.n₀ ctx.m₀ + r =
      2 + (ctx.n₀ + (ctx.n₀ + (1 + (1 + (2 * ctx.m₀ + r))))) by wr_omega]
  sep_apply Assn.free_add' uDst ctx.c uRem
  sep_apply Assn.free_add' h 2 (ctx.n₀ + (ctx.n₀ + (1 + (1 + (2 * ctx.m₀ + r)))))
  sep_apply Assn.free_add' (h + 2) ctx.n₀ (ctx.n₀ + (1 + (1 + (2 * ctx.m₀ + r))))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀) ctx.n₀ (1 + (1 + (2 * ctx.m₀ + r)))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + ctx.n₀) 1 (1 + (2 * ctx.m₀ + r))
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + ctx.n₀ + 1) 1 (2 * ctx.m₀ + r)
  sep_apply Assn.free_add' (h + 2 + ctx.n₀ + ctx.n₀ + 1 + 1) (2 * ctx.m₀) r
  wr_set keepP := h + 2
  wr_set newIdP := keepP + ctx.n₀
  wr_set fAddr := newIdP + ctx.n₀
  rw [show fAddr + 1 + 1 = fAddr + 2 by wr_omega]
  sep_step; sep_step; sep_step; sep_step
  -- Pass 1: build `keep`, `newId`, `U_i`
  let cvP (k : ℕ) := (List.range k).filter fun u => decide (alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0)
  let kpP (k : ℕ) := (List.range k).map (fun u => if alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0 then 1 else 0) ++
    List.replicate (ctx.n₀ - k) 0
  let nidP (k : ℕ) := (List.range k).map (fun u => if alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0 then cNewId alive ctx.inX u else 0) ++
    List.replicate (ctx.n₀ - k) 0
  let uGP (k : ℕ) := (cvP k).map (fun u => origV.getD u 0) ++ List.replicate (ctx.c - (cvP k).length) 0
  have hcv_le_c : ∀ k ≤ ctx.n₀, (cvP k).length ≤ ctx.c := fun k hk => by
    have h1 : (cvP k).length ≤ (cVerts ctx.n₀ alive ctx.inX).length := by
      have hsp : List.range ctx.n₀ = List.range k ++ (List.range (ctx.n₀ - k)).map (k + ·) := by
        have h := List.range_add (n := k) (m := ctx.n₀ - k)
        rwa [Nat.add_sub_of_le hk] at h
      have h2 := congrArg (fun l => (l.filter fun u => decide (alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0)).length) hsp
      rw [List.filter_append, List.length_append] at h2
      dsimp only [cvP, cVerts]; wr_omega
    exact h1.trans (cVerts_length_le_c hinv)
  have hkp0 : Assn.free keepP ctx.n₀ = Assn.list keepP (kpP 0) := by simp [Assn.free, kpP]
  have hnid0 : Assn.free newIdP ctx.n₀ = Assn.list newIdP (nidP 0) := by simp [Assn.free, nidP]
  have huG0 : Assn.free uDst ctx.c = Assn.list uDst (uGP 0) := by simp [Assn.free, uGP, cvP]
  rw [hkp0, hnid0, huG0]
  sep_for (fun u (tmp : ℕ × ℕ × ℕ) =>
    ⟨[oS, nbS, aliveP, inXP, origVP, ctx.n₀, ctx.m₀, uDst, h, keepP, newIdP, fAddr,
      (cvP u).length, u, tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0, 0],
      u ≤ ctx.n₀,
      135 * (ctx.n₀ - u) + 150 * ctx.n₀ + 210 * ctx.m₀ + 210,
      [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
       Assn.list aliveP alive, Assn.list inXP ctx.inX, Assn.list origVP origV,
       Assn.list uDst (uGP u), Assn.free (uDst + ctx.c) uRem,
       Assn.free h 2, Assn.list keepP (kpP u), Assn.list newIdP (nidP u),
       Assn.free fAddr 1, Assn.free (fAddr + 1) 1, Assn.free (fAddr + 2) (2 * ctx.m₀),
       Assn.free (fAddr + 2 + 2 * ctx.m₀) r]⟩)
    with ⟨au_t, ix_t, og_t⟩
  · have hu_al : u < alive.length := by rw [hinv.alive_len]; exact hhi
    have hu_inX : u < ctx.inX.length := by rw [ctx.hInX_len]; exact hhi
    have hu_orig : u < origV.length := by rw [horigLen]; exact hhi
    have hkp_len : (kpP u).length = ctx.n₀ := by simp [kpP]; wr_omega
    have hnid_len : (nidP u).length = ctx.n₀ := by simp [nidP]; wr_omega
    have huG_len : (uGP u).length = ctx.c := by
      have := hcv_le_c u (by wr_omega); simp [uGP]; wr_omega
    sep_step -- au := mem[aliveP + u]
    sep_step -- ix := mem[inXP + u]
    sep_step -- if au
    · have hal1 : alive.getD u 0 = 1 :=
        (hinv.alive_bin u hhi).resolve_left (by rw [List.getD_eq_getElem _ 0 hu_al]; exact hcond)
      sep_step -- if ix == 0
      · have hin0 : ctx.inX.getD u 0 = 0 := by rw [List.getD_eq_getElem _ 0 hu_inX]; wr_omega
        have hcv_step : cvP (u + 1) = cvP u ++ [u] := by
          simp only [cvP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            hal1, hin0, and_self, decide_true, ↓reduceIte]
        have hcv_lt : (cvP u).length < ctx.c := by
          have := hcv_le_c (u + 1) (by wr_omega); rw [hcv_step, List.length_append, List.length_singleton] at this; wr_omega
        have hkp_step : (kpP u).set u 1 = kpP (u + 1) := by
          have hlen1 : ((List.range u).map fun w => if alive.getD w 0 = 1 ∧ ctx.inX.getD w 0 = 0 then 1 else 0).length = u := by simp
          have hset := list_set_pad_one ((List.range u).map fun w => if alive.getD w 0 = 1 ∧ ctx.inX.getD w 0 = 0 then 1 else 0) (ctx.n₀ - u) 1 (by wr_omega)
          rw [hlen1] at hset
          unfold kpP; rw [hset, List.range_succ, List.map_append, List.map_singleton, ite_eq_left ⟨hal1, hin0⟩,
            show ctx.n₀ - u - 1 = ctx.n₀ - (u + 1) by wr_omega]
        have hnid_step : (nidP u).set u (cvP u).length = nidP (u + 1) := by
          have hlen1 : ((List.range u).map fun w => if alive.getD w 0 = 1 ∧ ctx.inX.getD w 0 = 0 then cNewId alive ctx.inX w else 0).length = u := by simp
          have hset := list_set_pad_one ((List.range u).map fun w => if alive.getD w 0 = 1 ∧ ctx.inX.getD w 0 = 0 then cNewId alive ctx.inX w else 0) (ctx.n₀ - u) (cvP u).length (by wr_omega)
          rw [hlen1] at hset
          unfold nidP; rw [hset, List.range_succ, List.map_append, List.map_singleton, ite_eq_left ⟨hal1, hin0⟩,
            show ctx.n₀ - u - 1 = ctx.n₀ - (u + 1) by wr_omega]; rfl
        have hog_get : origV[u]'(by rw [horigLen]; exact hhi) = origV.getD u 0 := (List.getD_eq_getElem _ _ _).symm
        have huG_step : (uGP u).set (cvP u).length (origV.getD u 0) = uGP (u + 1) := by
          have hlen1 : ((cvP u).map fun w => origV.getD w 0).length = (cvP u).length := by simp
          have hset := list_set_pad_one ((cvP u).map fun w => origV.getD w 0) (ctx.c - (cvP u).length) (origV.getD u 0) (by wr_omega)
          rw [hlen1] at hset
          unfold uGP; rw [hset, hcv_step, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
            show ctx.c - (cvP u).length - 1 = ctx.c - ((cvP u).length + 1) by wr_omega]
        sep_step; sep_step -- seq_assoc + mem[keepP + u] := 1
        sep_step; sep_step -- seq_assoc + mem[newIdP + u] := nC
        sep_step; sep_step -- seq_assoc + og := mem[origVP + u]
        rw [hog_get]
        sep_step; sep_step -- seq_assoc + mem[uDst + nC] := og
        sep_step -- nC := nC + 1
        subst hnC
        rw [hkp_step, hnid_step, huG_step, show (cvP u).length + 1 = (cvP (u + 1)).length by rw [hcv_step]; simp]
        sep_run
      · have hnot : ¬ (alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0) := by rw [List.getD_eq_getElem _ 0 hu_inX]; wr_omega
        have hcv_step : cvP (u + 1) = cvP u := by
          simp only [cvP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
            decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hkp_step : kpP (u + 1) = kpP u := by
          unfold kpP; rw [List.range_succ, List.map_append, List.map_singleton, ite_eq_right hnot,
            List.append_assoc, show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.replicate_succ, List.cons_append, List.nil_append]
        have hnid_step : nidP (u + 1) = nidP u := by
          unfold nidP; rw [List.range_succ, List.map_append, List.map_singleton, ite_eq_right hnot,
            List.append_assoc, show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.replicate_succ, List.cons_append, List.nil_append]
        have huG_eq : uGP (u + 1) = uGP u := by simp [uGP, hcv_step]
        rw [← hcv_step, ← hkp_step, ← hnid_step, ← huG_eq]
        sep_run
    · have hnot : ¬ (alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0) := by rw [List.getD_eq_getElem _ 0 hu_al]; wr_omega
      have hcv_step : cvP (u + 1) = cvP u := by
        simp only [cvP, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
          decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hkp_step : kpP (u + 1) = kpP u := by
        unfold kpP; rw [List.range_succ, List.map_append, List.map_singleton, ite_eq_right hnot,
          List.append_assoc, show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.replicate_succ, List.cons_append, List.nil_append]
      have hnid_step : nidP (u + 1) = nidP u := by
        unfold nidP; rw [List.range_succ, List.map_append, List.map_singleton, ite_eq_right hnot,
          List.append_assoc, show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.replicate_succ, List.cons_append, List.nil_append]
      have huG_eq : uGP (u + 1) = uGP u := by simp [uGP, hcv_step]
      rw [← hcv_step, ← hkp_step, ← hnid_step, ← huG_eq]
      sep_run
  · -- Pass 2: build `F_comp.edges` via `folioApexExtractCompVert`
    have hcv_fin : cvP ctx.n₀ = cVerts ctx.n₀ alive ctx.inX := rfl
    have hkp_fin : kpP ctx.n₀ = cKeepArr ctx.n₀ alive ctx.inX := by simp [kpP, cKeepArr]
    have hnid_fin : nidP ctx.n₀ = cNewIdArr ctx.n₀ alive ctx.inX := by simp [nidP, cNewIdArr]
    have huG_fin : uGP ctx.n₀ = folioApexCompU origV ctx alive ++ List.replicate (ctx.c - (folioApexCompU origV ctx alive).length) 0 := by
      simp [uGP, folioApexCompU, hcv_fin]
    rw [hcv_fin, hkp_fin, hnid_fin, huG_fin]
    wr_set F := folioApexCompResGraph ctx alive
    wr_set U_i := folioApexCompU origV ctx alive
    sep_step; sep_step
    let fE_pre (k : ℕ) : List (ℕ × ℕ) := (List.range k).flatMap fun u => cEdgesVert ctx.H alive ctx.inX u
    let remDeg (k : ℕ) : ℕ := ((List.range (ctx.n₀ - k)).map fun j => (incNbrList ctx.H (k + j)).length).sum
    have hremDeg0 : remDeg 0 = 2 * ctx.m₀ := by
      have hsum : ∀ m, ((List.range m).map fun j => (incNbrList ctx.H j).length).sum =
          start (incNbrList ctx.H) m := fun m => by
        induction m with
        | zero => simp [start]
        | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, start_succ]; simp
      simp only [remDeg, Nat.sub_zero, Nat.zero_add, hsum ctx.n₀]
      have := start_incNbrList_eq ctx.hValid; dsimp [FolioApexCompCtx.n₀, FolioApexCompCtx.m₀] at *; wr_omega
    have hfE_le : ∀ k ≤ ctx.n₀, (fE_pre k).length ≤ ctx.m₀ := fun k hk => by
      have h1 : (fE_pre k).length ≤ F.m := by
        have hsp : List.range ctx.n₀ = List.range k ++ (List.range (ctx.n₀ - k)).map (k + ·) := by
          have h := List.range_add (n := k) (m := ctx.n₀ - k); rwa [Nat.add_sub_of_le hk] at h
        have h2 := congrArg (fun l => (l.flatMap fun u => cEdgesVert ctx.H alive ctx.inX u).length) hsp
        rw [List.flatMap_append, List.length_append] at h2
        dsimp only [fE_pre, F, folioApexCompResGraph, Graph.m, FolioApexCompCtx.n₀] at h2 ⊢; wr_omega
      exact h1.trans folioApexCompResGraph_m_le
    have hbuf0 : Assn.free (fAddr + 2) (2 * ctx.m₀) =
        Assn.list (fAddr + 2) (edgeCells (fE_pre 0) ++ List.replicate (2 * ctx.m₀ - 2 * (fE_pre 0).length) 0) := by
      simp [Assn.free, fE_pre, edgeCells]
    rw [hbuf0]
    sep_for (fun u (tmp : ℕ × ℕ) =>
      ⟨[oS, nbS, aliveP, inXP, origVP, ctx.n₀, ctx.m₀, uDst, h, keepP, newIdP, fAddr,
        F.n, u, au_t, ix_t, og_t, fAddr + 2, (fE_pre u).length, tmp.1, tmp.2],
        u ≤ ctx.n₀,
        130 * (ctx.n₀ - u) + 95 * remDeg u + 90,
        [Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H),
         Assn.list aliveP alive, Assn.list inXP ctx.inX, Assn.list origVP origV,
         Assn.list uDst (U_i ++ List.replicate (ctx.c - U_i.length) 0), Assn.free (uDst + ctx.c) uRem,
         Assn.free h 2, Assn.list keepP (cKeepArr ctx.n₀ alive ctx.inX),
         Assn.list newIdP (cNewIdArr ctx.n₀ alive ctx.inX),
         Assn.free fAddr 1, Assn.free (fAddr + 1) 1,
         Assn.list (fAddr + 2) (edgeCells (fE_pre u) ++ List.replicate (2 * ctx.m₀ - 2 * (fE_pre u).length) 0),
         Assn.free (fAddr + 2 + 2 * ctx.m₀) r]⟩)
      with ⟨ku2, iu2⟩
    · have hrem_step : remDeg u = (incNbrList ctx.H u).length + remDeg (u + 1) := by
        unfold remDeg
        rw [show ctx.n₀ - u = (ctx.n₀ - (u + 1)) + 1 by wr_omega, List.range_succ_eq_map,
            List.map_cons, List.map_map, List.sum_cons, Nat.add_zero]
        congr 2; apply List.map_congr_left; intro j _; dsimp; rw [show u + (j + 1) = u + 1 + j by wr_omega]
      have hHval : ctx.H.IsValid := ctx.hValid
      have hku_len : u < (cKeepArr ctx.n₀ alive ctx.inX).length := by rw [cKeepArr_length]; exact hhi
      have hku_get : (cKeepArr ctx.n₀ alive ctx.inX)[u]'hku_len =
          if alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0 then 1 else 0 := by simp [cKeepArr]
      sep_step -- ku := mem[keepP + u]
      rw [hku_get] at hku; subst hku
      sep_step -- if ku
      · have hkeep1 : alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0 := by
          by_contra hnot; rw [ite_eq_right hnot] at hcond; wr_omega
        have hu_nid : u < (cNewIdArr ctx.n₀ alive ctx.inX).length := by rw [cNewIdArr_length]; exact hhi
        have hiu_get : (cNewIdArr ctx.n₀ alive ctx.inX)[u]'hu_nid =
            cNewId alive ctx.inX u := by
          simp only [cNewIdArr, List.getElem_map, List.getElem_range, ite_eq_left hkeep1]
        have hfE_step : fE_pre (u + 1) = fE_pre u ++
            ((incNbrList ctx.H u).filterMap fun v =>
              if u < v ∧ alive.getD v 0 = 1 ∧ ctx.inX.getD v 0 = 0 then
                some (cNewId alive ctx.inX u, cNewId alive ctx.inX v)
              else none) := by
          simp only [fE_pre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, cEdgesVert, hkeep1, and_self, ↓reduceIte]
        have hcap_u : (fE_pre u).length + ((incNbrList ctx.H u).filterMap fun v =>
            if u < v ∧ alive.getD v 0 = 1 ∧ ctx.inX.getD v 0 = 0 then
              some (cNewId alive ctx.inX u, cNewId alive ctx.inX v)
            else none).length ≤ ctx.m₀ := by
          have := hfE_le (u + 1) (by wr_omega); rw [hfE_step, List.length_append] at this; exact this
        have hHval : ctx.H.IsValid := ctx.hValid
        have hexpLenH : exposed.length = ctx.H.n := hinv.exposed_len
        have hexpBinH : ∀ v < ctx.H.n, exposed.getD v 0 = 0 ∨ exposed.getD v 0 = 1 := hinv.exposed_bin
        sep_step -- seq_assoc
        sep_step -- iu := mem[newIdP + u]
        rw [hiu_get] at hiu; subst hiu
        sep_apply (show Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) = Assn.adj oS nbS ctx.H.n (incNbrList ctx.H) from rfl)
        have hoS_H : oS + ctx.H.n + 1 < 2 ^ w := by change oS + ctx.n₀ + 1 < 2 ^ w; wr_omega
        have hnbS_H : nbS + start (incNbrList ctx.H) ctx.H.n < 2 ^ w := by
          change nbS + start (incNbrList ctx.H) ctx.n₀ < 2 ^ w; wr_omega
        have hkeepP_H : keepP + ctx.H.n < 2 ^ w := by change keepP + ctx.n₀ < 2 ^ w; wr_omega
        have hnewIdP_H : newIdP + ctx.H.n < 2 ^ w := by change newIdP + ctx.n₀ < 2 ^ w; wr_omega
        sep_step from (⟨ctx.H, alive, ctx.inX, u, fE_pre u, ctx.m₀⟩ : FolioApexExtCVertArg)
        sep_apply (show Assn.adj oS nbS ctx.H.n (incNbrList ctx.H) = Assn.adj oS nbS ctx.n₀ (incNbrList ctx.H) from rfl)
        subst hcnt
        rw [← hfE_step]
        sep_run
      · have hkeep0 : ¬ (alive.getD u 0 = 1 ∧ ctx.inX.getD u 0 = 0) := by
          intro hk; rw [ite_eq_left hk] at hcond; wr_omega
        have hfE_step : fE_pre (u + 1) = fE_pre u := by
          simp only [fE_pre, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, cEdgesVert, ite_eq_right hkeep0]
        rw [← hfE_step]
        sep_run
    · have hfE_fin : fE_pre ctx.n₀ = F.edges := rfl
      rw [hfE_fin]
      sep_apply Assn.free_add' h 1 1
      sep_step; sep_step; sep_step; sep_step
      have hFn_le : F.n ≤ ctx.c := cVerts_length_le_c hinv
      have hFm_le : F.m ≤ ctx.m₀ := folioApexCompResGraph_m_le
      have hU_len : U_i.length = F.n := by simp [U_i, folioApexCompU, F, folioApexCompResGraph]
      have hF_enc : F.encode.length = 2 + 2 * F.m := graph_encode_length F
      sep_apply Assn.list_append uDst U_i (List.replicate (ctx.c - U_i.length) 0)
      have hu_free_merge : Assn.list (uDst + U_i.length) (List.replicate (ctx.c - U_i.length) 0) *
          Assn.free (uDst + ctx.c) uRem = Assn.free (uDst + U_i.length) (ctx.c - U_i.length + uRem) := by
        change Assn.free (uDst + U_i.length) (ctx.c - U_i.length) * Assn.free (uDst + ctx.c) uRem = _
        rw [show uDst + ctx.c = uDst + U_i.length + (ctx.c - U_i.length) by wr_omega]
        exact (Assn.free_add' (uDst + U_i.length) (ctx.c - U_i.length) uRem).symm
      sep_apply hu_free_merge
      sep_apply Assn.list_le_block (cKeepArr_length ctx.n₀ alive ctx.inX)
      sep_apply Assn.list_le_block (cNewIdArr_length ctx.n₀ alive ctx.inX)
      sep_apply block_merge_len' keepP ctx.n₀ ctx.n₀
      sep_apply list_pad_split' (fAddr + 2) (edgeCells F.edges) (2 * ctx.m₀ - 2 * F.edges.length)
      have hpt1 : Assn.list fAddr ((List.replicate 1 0).set 0 F.n) = (fAddr ↦ F.n) := by simp [Assn.list]
      have hpt2 : Assn.list (fAddr + 1) ((List.replicate 1 0).set 0 F.edges.length) = (fAddr + 1 ↦ F.m) := by simp [Assn.list, Graph.m]
      have hpt3 : Assn.list h ((List.replicate 1 0).set 0 F.n) = (h ↦ F.n) := by simp [Assn.list]
      have hpt4 : Assn.list (h + 1) ((List.replicate 1 0).set 0 F.edges.length) = (h + 1 ↦ F.m) := by simp [Assn.list, Graph.m]
      rw [hpt1, hpt2, hpt3, hpt4]
      sep_apply (graph_encode_split' F fAddr).symm
      have hf_tail : Assn.block (fAddr + 2 + (edgeCells F.edges).length) (2 * ctx.m₀ - 2 * F.edges.length) =
          Assn.block (fAddr + F.encode.length) (2 + 2 * ctx.m₀ - F.encode.length) := by
        rw [length_edgeCells, hF_enc]; unfold Graph.m; congr 1 <;> wr_omega
      rw [hf_tail, show ctx.n₀ + ctx.n₀ = 2 * ctx.n₀ by wr_omega]
      have hret_eq : fAddr + 2 + 2 * ctx.m₀ = h + folioApexExtractCompSpace ctx.n₀ ctx.m₀ := by
        dsimp [fAddr, newIdP, keepP]; unfold folioApexExtractCompSpace; wr_omega
      have hret_eq2 : fAddr + 2 + ctx.m₀ + ctx.m₀ = h + folioApexExtractCompSpace ctx.n₀ ctx.m₀ := by wr_omega
      have hfAddr_eq : fAddr = h + 2 + 2 * ctx.n₀ := by dsimp [fAddr, newIdP, keepP]; wr_omega
      rw [hret_eq, hfAddr_eq]
      sep_run

/-! ### Verification of `folioApexMapTdBags` -/

set_option maxHeartbeats 1000000 in
theorem folioApexMapTdBags_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some folioApexMapTdBags) :
    Meets w prog f (folioApexMapTdBagsSpec w) := by
  sep_enter ⟨D, U, rem⟩ with hw1 hbagLt hencF huF houtF
  wr_set L := D.encode.length
  wr_set D' := folioApexMapTd U D
  have hL_eq : L = 2 + D.k + bagTotalSize D + 2 * D.treeEdges.length := treeDecomp_encode_length' D
  have hL'_eq : D'.encode.length = L := by
    dsimp only [L]
    unfold TreeDecomp.encode encLists encList
    rw [List.length_append, List.length_append]
    congr 1
    simp only [D', folioApexMapTd, List.length_cons, List.length_map, List.length_flatMap, List.map_map]
    congr 1; congr 1; apply List.map_congr_left; intro b _; simp
  sep_apply Assn.free_add' outAddr L rem
  have h0_lt : 0 < L := by wr_omega
  sep_step -- kBags := mem[encAddr]
  have hk0 : D.encode[0]'h0_lt = D.k := rfl
  rw [hk0] at hkBags; subst hkBags
  sep_step -- mem[outAddr] := kBags
  sep_step -- pos := 1
  let mapB (b : List ℕ) := b.map fun j => U.getD j 0
  let outP (t : ℕ) := (D.k :: ((D.bags.take t).map mapB).flatMap encList) ++
    List.replicate (L - (1 + ((D.bags.take t).flatMap encList).length)) 0
  have hmap_fl_len : ∀ ls : List (List ℕ), ((ls.map mapB).flatMap encList).length = (ls.flatMap encList).length := by
    intro ls; induction ls with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, encList, List.length_cons, mapB, List.length_map]
      rw [ih]
  have hout0 : (List.replicate L 0).set 0 D.k = outP 0 := by
    have := list_set_pad_one [] L D.k (by wr_omega)
    simpa [outP] using this
  rw [hout0]
  have hpos_le : ∀ t ≤ D.k, 1 + ((D.bags.take t).flatMap encList).length ≤ (encLists D.bags).length := fun t ht => by
    unfold TreeDecomp.k at ht
    rw [encLists_length', flatMap_encList_length', List.length_take_of_le ht]
    have hsp := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop t D.bags)
    simp only [List.map_append, List.sum_append] at hsp; wr_omega
  sep_for (fun t (tmp : ℕ × ℕ × ℕ × ℕ) =>
    let posT := 1 + ((D.bags.take t).flatMap encList).length
    ⟨[encAddr, uGAddr, outAddr, D.k, posT, t, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2, 0, 0, 0],
      t ≤ D.k,
      55 * (L - posT) + 45,
      [Assn.list encAddr D.encode, Assn.list uGAddr U,
       Assn.list outAddr (outP t), Assn.free (outAddr + L) rem]⟩)
    with ⟨bl_t, i_t, j_t, v_t⟩
  · wr_set posT := 1 + ((D.bags.take t).flatMap encList).length
    have ht_lt : t < D.bags.length := hhi
    wr_set bt := D.bags[t]'ht_lt
    have hpos_bound : posT + 1 + bt.length ≤ (encLists D.bags).length := by
      have h1 := hpos_le (t + 1) (by wr_omega)
      have h2 : (D.bags.take (t + 1)).flatMap encList = (D.bags.take t).flatMap encList ++ (bt.length :: bt) := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.flatMap_append, List.flatMap_singleton]; rfl
      rw [h2, List.length_append, List.length_cons] at h1; dsimp [posT]; wr_omega
    have hpos_lt : posT < D.encode.length := by
      have hL' : D.encode.length = L := rfl
      have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega
    have hbl_get : D.encode[posT]'hpos_lt = bt.length :=
      encLists_get_len D.bags (encPairs D.treeEdges) ht_lt
    have hout_len : (outP t).length = L := by
      simp only [outP, List.length_append, List.length_cons, hmap_fl_len, List.length_replicate]
      have := hpos_le t (by wr_omega); have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega
    let outIn (i : ℕ) :=
      (D.k :: ((D.bags.take t).map mapB).flatMap encList ++ [bt.length] ++ (bt.take i).map fun j => U.getD j 0) ++
      List.replicate (L - (posT + 1 + i)) 0
    have hout_set_bl : (outP t).set posT bt.length = outIn 0 := by
      have hlen1 : (D.k :: ((D.bags.take t).map mapB).flatMap encList).length = posT := by
        rw [List.length_cons, hmap_fl_len]; dsimp [posT]; wr_omega
      have hset := list_set_pad_one (D.k :: ((D.bags.take t).map mapB).flatMap encList) (L - posT) bt.length
        (by have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega)
      rw [hlen1] at hset
      unfold outP outIn
      rw [hset]
      simp only [List.take_zero, List.map_nil, List.append_nil, Nat.add_zero,
        show L - posT - 1 = L - (posT + 1) by wr_omega]
    sep_step -- blen := mem[encAddr + pos]
    rw [hbl_get] at hblen; subst hblen
    sep_step -- mem[outAddr + pos] := blen
    rw [hout_set_bl]
    sep_step -- pos := pos + 1
    sep_for (fun i (tmp2 : ℕ × ℕ) =>
      ⟨[encAddr, uGAddr, outAddr, D.k, posT + 1 + i, t, bt.length, i, tmp2.1, tmp2.2, 0, 0, 0],
        i ≤ bt.length,
        45 * (bt.length - i) + 55 * (L - (posT + 1 + bt.length)) + 50,
        [Assn.list encAddr D.encode, Assn.list uGAddr U,
         Assn.list outAddr (outIn i), Assn.free (outAddr + L) rem]⟩)
      with ⟨jv, vv⟩
    · have hpos_el_lt : posT + 1 + i < D.encode.length := by
        have hL' : D.encode.length = L := rfl; have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega
      have hget_el : D.encode[posT + 1 + i]'hpos_el_lt = bt[i]'hhi_1 :=
        encLists_get_elem D.bags (encPairs D.treeEdges) ht_lt hhi_1
      have hbt_lt : bt[i]'hhi_1 < U.length := hbagLt bt (List.getElem_mem ht_lt) _ (List.getElem_mem hhi_1)
      have hget_u : U[bt[i]'hhi_1]'hbt_lt = U.getD (bt[i]'hhi_1) 0 := (List.getD_eq_getElem _ _ _).symm
      have hi_le_bt : i ≤ bt.length := Nat.le_of_lt hhi_1
      have houtIn_len : (outIn i).length = L := by
        simp only [outIn, List.length_append, List.length_cons, hmap_fl_len,
          List.length_map, List.length_take_of_le hi_le_bt, List.length_replicate]
        have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; dsimp [posT]; wr_omega
      have houtIn_step : (outIn i).set (posT + 1 + i) (U.getD (bt[i]'hhi_1) 0) = outIn (i + 1) := by
        have hlen1 : (D.k :: ((D.bags.take t).map mapB).flatMap encList ++ [bt.length] ++
            (bt.take i).map fun j => U.getD j 0).length = posT + 1 + i := by
          simp only [List.length_append, List.length_cons, hmap_fl_len,
            List.length_map, List.length_take_of_le hi_le_bt]
          dsimp [posT]; wr_omega
        have hset := list_set_pad_one (D.k :: ((D.bags.take t).map mapB).flatMap encList ++ [bt.length] ++
            (bt.take i).map fun j => U.getD j 0) (L - (posT + 1 + i)) (U.getD (bt[i]'hhi_1) 0)
            (by have := encLists_length' D.bags; unfold TreeDecomp.k bagTotalSize at *; wr_omega)
        rw [hlen1] at hset
        unfold outIn
        rw [hset, List.append_assoc (D.k :: ((D.bags.take t).map mapB).flatMap encList ++ [bt.length])]
        have htake_b : (bt.take (i + 1)).map (fun j => U.getD j 0) =
            (bt.take i).map (fun j => U.getD j 0) ++ [U.getD (bt[i]'hhi_1) 0] := by
          rw [List.take_succ_eq_append_getElem hhi_1, List.map_append, List.map_singleton]
        rw [← htake_b, show L - (posT + 1 + i) - 1 = L - (posT + 1 + (i + 1)) by wr_omega]
      sep_step -- j := mem[encAddr + pos]
      rw [hget_el] at hj; subst hj
      sep_step -- v := mem[uGAddr + j]
      rw [hget_u] at hv; subst hv
      sep_step -- mem[outAddr + pos] := v
      rw [houtIn_step]
      sep_step -- pos := pos + 1
    · have hpos_next : posT + 1 + bt.length = 1 + ((D.bags.take (t + 1)).flatMap encList).length := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.flatMap_append, List.flatMap_singleton]
        simp only [encList, List.length_append, List.length_cons]
        dsimp only [posT, bt]; wr_omega
      have hout_fin : outIn bt.length = outP (t + 1) := by
        simp only [outIn, outP, hpos_next, List.take_length]
        congr 1
        rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.map_singleton,
            List.flatMap_append, List.flatMap_singleton]
        simp [encList, mapB, bt, List.append_assoc]
      rw [hpos_next, hout_fin]
      sep_run
  · have hpos_end : 1 + ((D.bags.take D.k).flatMap encList).length = (encLists D.bags).length := by
      unfold TreeDecomp.k; rw [List.take_length]; unfold encLists; simp; wr_omega
    rw [hpos_end]
    have hout_mid : outP D.k = encLists D'.bags ++ List.replicate (L - (encLists D.bags).length) 0 := by
      unfold outP TreeDecomp.k; rw [List.take_length]
      have heq_p : 1 + (D.bags.flatMap encList).length = (encLists D.bags).length := by unfold encLists; simp; wr_omega
      rw [heq_p]; congr 1
      simp [D', folioApexMapTd, encLists, mapB]
    rw [hout_mid]
    have hmT_lt : (encLists D.bags).length < D.encode.length := by
      have hL' : D.encode.length = L := rfl; rw [hL', hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
    have hmT_get : D.encode[(encLists D.bags).length]'hmT_lt =
        D.treeEdges.length := encode_get_treeEdges_len' D
    have hlen_encL : (encLists D'.bags).length = (encLists D.bags).length := by
      unfold encLists; simp only [D', folioApexMapTd, List.length_cons, List.length_map]
      congr 1; exact hmap_fl_len D.bags
    let teOut (j : ℕ) := (encLists D'.bags ++ [D.treeEdges.length] ++ (edgeCells D.treeEdges).take j) ++
      List.replicate (L - ((encLists D.bags).length + 1 + j)) 0
    have hout_set_mT : (encLists D'.bags ++ List.replicate (L - (encLists D.bags).length) 0).set
        (encLists D.bags).length D.treeEdges.length = teOut 0 := by
      have hset := list_set_pad_one (encLists D'.bags) (L - (encLists D.bags).length) D.treeEdges.length
        (by rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega)
      rw [hlen_encL] at hset
      rw [hset]; simp only [teOut, List.take_zero, List.append_nil, Nat.add_zero,
        show L - (encLists D.bags).length - 1 = L - ((encLists D.bags).length + 1) by wr_omega]
    sep_step -- mT := mem[encAddr + pos]
    rw [hmT_get] at hmT; subst hmT
    sep_step -- mem[outAddr + pos] := mT
    rw [hout_set_mT]
    sep_step -- pos := pos + 1
    sep_step -- mT2 := mT + mT
    subst hmT2
    have hL_diff : L - (encLists D.bags).length = 1 + 2 * D.treeEdges.length := by
      rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
    sep_for (fun j (xv : ℕ) =>
      ⟨[encAddr, uGAddr, outAddr, D.k, (encLists D.bags).length + 1 + j, D.k, bl_t, i_t, j, v_t,
        D.treeEdges.length, D.treeEdges.length + D.treeEdges.length, xv],
        j ≤ D.treeEdges.length + D.treeEdges.length,
        40 * (D.treeEdges.length + D.treeEdges.length - j) + 25,
        [Assn.list encAddr D.encode, Assn.list uGAddr U,
         Assn.list outAddr (teOut j), Assn.free (outAddr + L) rem]⟩)
      with xv
    · have hj2 : j < 2 * D.treeEdges.length := by wr_omega
      have hj_ec : j ≤ (edgeCells D.treeEdges).length := by rw [length_edgeCells]; wr_omega
      have hte_pos_lt : (encLists D.bags).length + 1 + j < D.encode.length := by
        have hL' : D.encode.length = L := rfl; rw [hL', hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
      have hget_te : D.encode[(encLists D.bags).length + 1 + j]'hte_pos_lt =
          (edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega) := encode_get_treeEdges_cell' D hj2
      have hte_len : (teOut j).length = L := by
        simp only [teOut, List.length_append, hlen_encL, List.length_singleton,
          List.length_take_of_le hj_ec, List.length_replicate]
        rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
      have hte_step : (teOut j).set ((encLists D.bags).length + 1 + j)
          ((edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega)) = teOut (j + 1) := by
        have hlen1 : (encLists D'.bags ++ [D.treeEdges.length] ++ (edgeCells D.treeEdges).take j).length =
            (encLists D.bags).length + 1 + j := by
          simp only [List.length_append, hlen_encL, List.length_singleton,
            List.length_take_of_le hj_ec]
        have hset := list_set_pad_one (encLists D'.bags ++ [D.treeEdges.length] ++ (edgeCells D.treeEdges).take j)
          (L - ((encLists D.bags).length + 1 + j)) ((edgeCells D.treeEdges)[j]'(by rw [length_edgeCells]; wr_omega))
          (by rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega)
        rw [hlen1] at hset
        unfold teOut
        rw [hset, List.append_assoc (encLists D'.bags ++ [D.treeEdges.length]),
            ← List.take_succ_eq_append_getElem (by rw [length_edgeCells]; wr_omega),
            show L - ((encLists D.bags).length + 1 + j) - 1 = L - ((encLists D.bags).length + 1 + (j + 1)) by wr_omega]
      sep_step -- x := mem[encAddr + pos]
      rw [hget_te] at hx; subst hx
      sep_step -- mem[outAddr + pos] := x
      rw [hte_step]
      sep_step -- pos := pos + 1
    · have hfin_pos : (encLists D.bags).length + 1 + (D.treeEdges.length + D.treeEdges.length) = L := by
        rw [hL_eq, encLists_length']; unfold TreeDecomp.k bagTotalSize; wr_omega
      have hfin_out : teOut (D.treeEdges.length + D.treeEdges.length) = D'.encode := by
        unfold teOut TreeDecomp.encode encPairs
        rw [hfin_pos, Nat.sub_self, List.replicate_zero, List.append_nil,
            ← length_edgeCells D.treeEdges, List.take_length]
        simp [D', folioApexMapTd, edgeCells, List.append_assoc]
      rw [hfin_pos, hfin_out]
      sep_run

end FolioApexExit

end

end MinorDecomp
