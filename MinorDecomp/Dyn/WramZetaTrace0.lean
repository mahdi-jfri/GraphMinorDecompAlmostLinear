module

public import MinorDecomp.Dyn.WramZetaTraceMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Unique Vertex Marking and Appendix / 1-Child Traceback Matchers (`WramZetaTrace0`)

Implements and verifies the deterministic Word-RAM vertex-marking and candidate-matching
subroutines for top-down `zetaDP` traceback (`[Dyn2023, Lemma 4.23, App. A.3]`):

* `MarkSetRep` & `zetaMarkUnique` (`O(k + 1)`): marks `pVerts[0..k)` into persistent `(pInX,
  pXToV, pVToX, nX)` without re-zeroing unmarked entries of `inX`.
* `zetaCheckWQ`: checks `W_cand = W_target` and `∃ q ∈ qsOut, BKCharIso q q_target`.
* `zetaTraceAppCheck` & `zetaTraceApp`: scans `pClRow` for an appendix representative matching a
  target `ZetaEntry`.
* `zetaTraceOneCheck` & `zetaTraceOne`: scans a 1-child table `pTabY` for a matching child entry.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `zetaMarkUnique` (Persistent `inX` + Dense Numbering `(xToV, vToX)`) -/

section ZetaMarkUnique

/-- Persistent invariant maintaining an `n`-element `0/1` indicator `inX`, a dense vertex list
`xToV` of the marked set `S ⊆ {0..n-1}`, and its inverse map `vToX[v] = pos`. -/
def MarkSetRep (n : ℕ) (inX xToV vToX : List ℕ) (S : Finset ℕ) : Prop :=
  inX.length = n ∧ vToX.length = n ∧
  (∀ v ∈ S, v < n) ∧
  (∀ v < n, inX.getD v 0 = if v ∈ S then 1 else 0) ∧
  xToV.Nodup ∧ (∀ v, v ∈ xToV ↔ v ∈ S) ∧
  (∀ i (hi : i < xToV.length), vToX.getD (xToV[i]'hi) 0 = i)

lemma markSetRep_card {n : ℕ} {inX xToV vToX : List ℕ} {S : Finset ℕ}
    (h : MarkSetRep n inX xToV vToX S) : xToV.length = S.card := by
  have h1 : xToV.toFinset = S := by
    ext v; rw [List.mem_toFinset]; exact h.2.2.2.2.2.1 v
  rw [← h1, List.toFinset_card_of_nodup h.2.2.2.2.1]

lemma markSetRep_le_n {n : ℕ} {inX xToV vToX : List ℕ} {S : Finset ℕ}
    (h : MarkSetRep n inX xToV vToX S) : xToV.length ≤ n := by
  rw [markSetRep_card h]
  have hsub : S ⊆ Finset.range n := fun v hv => Finset.mem_range.mpr (h.2.2.1 v hv)
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma markSetRep_insert {n : ℕ} {inX xToV vToX : List ℕ} {S : Finset ℕ} {v : ℕ}
    (h : MarkSetRep n inX xToV vToX S) (hv : v < n) (hnot : v ∉ S) :
    MarkSetRep n (inX.set v 1) (xToV ++ [v]) (vToX.set v xToV.length) (insert v S) := by
  rcases h with ⟨hin, hvx, hSn, hget, hnd, hmem, hinv⟩
  refine ⟨by simp [hin], by simp [hvx],
    fun u hu => by rcases Finset.mem_insert.mp hu with rfl | hS; exact hv; exact hSn u hS,
    fun u hu => ?_, ?_, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv
      rw [List.getD_eq_getElem _ 0 (by simp [hin]; exact hv), List.getElem_set_self]
      simp
    · rw [List.getD_eq_getElem _ 0 (by simp [hin]; exact hu), List.getElem_set_ne (Ne.symm huv),
          ← List.getD_eq_getElem _ 0 (by wr_omega), hget u hu]
      simp [huv]
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst b
      intro heq; exact hnot ((hmem a).mp ha |> fun hS => heq ▸ hS)⟩
  · intro u
    simp only [List.mem_append, List.mem_singleton, Finset.mem_insert, hmem u, or_comm]
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < xToV.length
    · rw [List.getElem_append_left hlt]
      have hne : xToV[i]'hlt ≠ v := fun heq => hnot ((hmem v).mp (heq ▸ List.getElem_mem hlt))
      have hlt_n : xToV[i]'hlt < n := hSn _ ((hmem _).mp (List.getElem_mem hlt))
      rw [List.getD_eq_getElem _ 0 (by simp [hvx]; exact hlt_n), List.getElem_set_ne (Ne.symm hne),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact hinv i hlt
    · have hi_eq : i = xToV.length := by wr_omega
      subst hi_eq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ 0 (by simp [hvx]; exact hv), List.getElem_set_self]

/-- Marks each vertex `v ∈ pVerts[0..k)` in `pInX`, appending newly seen vertices to `pXToV[nX..]`
and recording `pVToX[v] := cur` (`O(k + 1)`). -/
wram_def zetaMarkUnique (pVerts, k, pInX, pXToV, pVToX, nX) {
  i := 0
  cur := nX
  while i < k {
    v := mem[pVerts + i]
    f := mem[pInX + v]
    if f == 0 {
      mem[pInX + v] := 1
      mem[pXToV + cur] := v
      mem[pVToX + v] := cur
      cur := cur + 1
    }
    i := i + 1
  }
  return cur
}

structure ZetaMarkUniqueIn where
  n : ℕ
  vs : List ℕ
  inX : List ℕ
  xToV : List ℕ
  vToX : List ℕ
  S : Finset ℕ

def zetaMarkUniqueSpec (ws : ℕ) : Spec ZetaMarkUniqueIn where
  pre := fun d args =>
    ⨆ (pVerts : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ),
      ⌜args = [pVerts, d.vs.length, pInX, pXToV, pVToX, d.xToV.length] ∧
        MarkSetRep d.n d.inX d.xToV d.vToX d.S ∧
        (∀ v ∈ d.vs, v < d.n) ∧
        d.n + d.vs.length + 32 < 2 ^ ws⌝ *
      Assn.list pVerts d.vs *
      Assn.list pInX d.inX *
      Assn.list pXToV d.xToV *
      Assn.block (pXToV + d.xToV.length) (d.n - d.xToV.length) *
      Assn.list pVToX d.vToX
  post := fun d args nXOut =>
    ⨆ (pVerts : ℕ) (pInX : ℕ) (pXToV : ℕ) (pVToX : ℕ)
      (inX' : List ℕ) (xToV' : List ℕ) (vToX' : List ℕ),
      ⌜args = [pVerts, d.vs.length, pInX, pXToV, pVToX, d.xToV.length] ∧
        nXOut = xToV'.length ∧
        MarkSetRep d.n inX' xToV' vToX' (d.S ∪ d.vs.toFinset)⌝ *
      Assn.list pVerts d.vs *
      Assn.list pInX inX' *
      Assn.list pXToV xToV' *
      Assn.block (pXToV + xToV'.length) (d.n - xToV'.length) *
      Assn.list pVToX vToX'

private lemma block_pop_one_zt (p m : ℕ) (hm : 0 < m) :
    Assn.block p m = (⨆ w : ℕ, Assn.list p [w]) * Assn.block (p + 1) (m - 1) := by
  have hm' : m = 1 + (m - 1) := by wr_omega
  conv_lhs => rw [hm', Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun w : ℕ => Assn.list p [w]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro w
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [w])

private irreducible_def MarkUniqueInv (d : ZetaMarkUniqueIn) (i : ℕ)
    (inX xToV vToX : List ℕ) : Prop :=
  i ≤ d.vs.length ∧ MarkSetRep d.n inX xToV vToX (d.S ∪ (d.vs.take i).toFinset)

theorem zetaMarkUnique_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some zetaMarkUnique) :
    Meets ws prog f ((zetaMarkUniqueSpec ws).withCost fun d _ => 70 * d.vs.length + 30) := by
  sep_enter d with hrep hvs_n hws
  have hxlen0 : d.xToV.length ≤ d.n := markSetRep_le_n hrep
  sep_apply (show Assn.block (pXToV + d.xToV.length) (d.n - d.xToV.length) =
    ⨆ pad0 : List ℕ, ⌜pad0.length = d.n - d.xToV.length⌝ *
      Assn.list (pXToV + d.xToV.length) pad0 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpV_end : 0 < d.vs.length → pVerts + d.vs.length ≤ 2 ^ ws := fun h => by
    have := ‹d.vs ≠ [] → pVerts + d.vs.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos h); wr_omega
  have hpInX_end : 0 < d.n → pInX + d.n ≤ 2 ^ ws := fun h => by
    have := ‹d.inX ≠ [] → pInX + d.inX.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by rw [hrep.1]; exact h))
    rw [hrep.1] at this; exact this
  have hpVToX_end : 0 < d.n → pVToX + d.n ≤ 2 ^ ws := fun h => by
    have := ‹d.vToX ≠ [] → pVToX + d.vToX.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by rw [hrep.2.1]; exact h))
    rw [hrep.2.1] at this; exact this
  have hpXToV_end : 0 < d.n → pXToV + d.n ≤ 2 ^ ws := fun h => by
    by_cases hp0 : d.n - d.xToV.length = 0
    · have := ‹d.xToV ≠ [] → pXToV + d.xToV.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    · have := ‹pad0 ≠ [] → pXToV + d.xToV.length + pad0.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pXToV + d.xToV.length) (n := d.n - d.xToV.length) ‹pad0.length = d.n - d.xToV.length›)
  sep_step -- i := 0
  sep_step -- cur := nX
  have hinv0 : MarkUniqueInv d 0 d.inX d.xToV d.vToX := by
    rw [MarkUniqueInv_def]; refine ⟨Nat.zero_le _, ?_⟩
    simpa [List.take_zero] using hrep
  sep_while (fun st : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pVerts, d.vs.length, pInX, pXToV, pVToX, d.xToV.length, st.1, st.2.2.1.length, st.2.2.2.2.1, st.2.2.2.2.2],
      MarkUniqueInv d st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      70 * (d.vs.length - st.1) + 12,
      [Assn.list pVerts d.vs, Assn.list pInX st.2.1, Assn.list pXToV st.2.2.1,
       Assn.block (pXToV + st.2.2.1.length) (d.n - st.2.2.1.length),
       Assn.list pVToX st.2.2.2.1]⟩ : SInv))
    (fun st => d.vs.length - st.1)
    from (0, d.inX, d.xToV, d.vToX, 0, 0)
    with ⟨i, inX, xToV, vToX, v0, f0⟩
  · rw [MarkUniqueInv_def] at hinv; rcases hinv with ⟨hi_le, hmrep⟩
    have hi_lt : i < d.vs.length := by wr_omega
    have hv_n : d.vs[i]'hi_lt < d.n := hvs_n _ (List.getElem_mem hi_lt)
    have hx_le : xToV.length ≤ d.n := markSetRep_le_n hmrep
    have htake_s : (d.vs.take (i + 1)).toFinset = insert (d.vs[i]'hi_lt) (d.vs.take i).toFinset := by
      rw [List.take_succ_eq_append_getElem hi_lt, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, Finset.union_comm]; simp
    have hS_next : d.S ∪ (d.vs.take (i + 1)).toFinset = insert (d.vs[i]'hi_lt) (d.S ∪ (d.vs.take i).toFinset) := by
      rw [htake_s, Finset.union_insert]
    have hin_len : inX.length = d.n := hmrep.1
    have hvx_len : vToX.length = d.n := hmrep.2.1
    have hpV_i : pVerts + i < 2 ^ ws := by have := hpV_end (by wr_omega); wr_omega
    have hpInX_v : pInX + d.vs[i]'hi_lt < 2 ^ ws := by have := hpInX_end (by wr_omega); wr_omega
    have hpVToX_v : pVToX + d.vs[i]'hi_lt < 2 ^ ws := by have := hpVToX_end (by wr_omega); wr_omega
    sep_step -- v := mem[pVerts + i]
    subst v
    sep_step -- f := mem[pInX + v]
    have hf_val : f_1 = if d.vs[i]'hi_lt ∈ d.S ∪ (d.vs.take i).toFinset then 1 else 0 := by
      rw [hf_1, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hmrep.2.2.2.1 _ hv_n
    sep_step -- if f == 0
    · have hv_not : d.vs[i]'hi_lt ∉ d.S ∪ (d.vs.take i).toFinset := by
        intro hmem; simp [hmem] at hf_val; wr_omega
      have hcard_lt : xToV.length < d.n := by
        rw [markSetRep_card hmrep]
        have hsub : insert (d.vs[i]'hi_lt) (d.S ∪ (d.vs.take i).toFinset) ⊆ Finset.range d.n := fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | h0
          · exact Finset.mem_range.mpr hv_n
          · exact Finset.mem_range.mpr (hmrep.2.2.1 u h0)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_range] at hle; wr_omega
      have hpX_c : pXToV + xToV.length < 2 ^ ws := by have := hpXToV_end (by wr_omega); wr_omega
      sep_step -- seq
      sep_step -- mem[pInX + v] := 1
      sep_apply (block_pop_one_zt (pXToV + xToV.length) (d.n - xToV.length) (by wr_omega))
      sep_step -- seq
      sep_step -- mem[pXToV + cur] := v
      sep_apply (show Assn.list pXToV xToV * Assn.list (pXToV + xToV.length) [d.vs[i]'hi_lt] =
        Assn.list pXToV (xToV ++ [d.vs[i]'hi_lt]) from (Assn.list_append pXToV xToV [d.vs[i]'hi_lt]).symm)
      sep_apply (show Assn.block (pXToV + xToV.length + 1) (d.n - xToV.length - 1) =
        Assn.block (pXToV + (xToV ++ [d.vs[i]'hi_lt]).length) (d.n - (xToV ++ [d.vs[i]'hi_lt]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- seq
      sep_step -- mem[pVToX + v] := cur
      sep_step -- cur := cur + 1
      have hinv' : MarkUniqueInv d (i + 1) (inX.set (d.vs[i]'hi_lt) 1)
          (xToV ++ [d.vs[i]'hi_lt]) (vToX.set (d.vs[i]'hi_lt) xToV.length) := by
        rw [MarkUniqueInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [hS_next]; exact markSetRep_insert hmrep hv_n hv_not
      sep_step -- i := i + 1
    · have hv_mem : d.vs[i]'hi_lt ∈ d.S ∪ (d.vs.take i).toFinset := by
        by_contra hnot; simp [hnot] at hf_val; wr_omega
      have hS_same : d.S ∪ (d.vs.take (i + 1)).toFinset = d.S ∪ (d.vs.take i).toFinset := by
        rw [hS_next, Finset.insert_eq_of_mem hv_mem]
      have hinv' : MarkUniqueInv d (i + 1) inX xToV vToX := by
        rw [MarkUniqueInv_def]; exact ⟨by wr_omega, hS_same.symm ▸ hmrep⟩
      sep_step -- skip
      sep_step -- i := i + 1
  · rw [MarkUniqueInv_def] at hinv; rcases hinv with ⟨hi_le, hmrep⟩
    have hi_eq : i = d.vs.length := by wr_omega
    subst hi_eq
    rw [List.take_of_length_le le_rfl] at hmrep
    sep_step -- return cur

end ZetaMarkUnique

/-! ## Section 2: `zetaCheckWQ`, `zetaTraceApp`, & `zetaTraceOne` -/

section ZetaTraceMatchers

private lemma repack_pQOut_tr {tw W : ℕ} (pQOut capOut : ℕ) {qsOut : List (BKState tw W)}
    (hle : qsOut.length ≤ capOut) :
    Assn.list pQOut (encodeBKStateList tw W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords tw W)
        ((capOut - qsOut.length) * bkStateWords tw W) ≤
    Assn.block pQOut (capOut * bkStateWords tw W) := by
  have h1 := Assn.list_le_block (a := pQOut) (encodeBKStateList_length tw W qsOut)
  have h2 := Assn.mul_le_mul_of_le h1 (le_refl (Assn.block (pQOut + qsOut.length * bkStateWords tw W)
    ((capOut - qsOut.length) * bkStateWords tw W)))
  rw [← Assn.block_add, ← Nat.add_mul, Nat.add_sub_of_le hle] at h2
  exact h2

/-- Checks whether `pWOut == pWTarget` (`B²` words) and `pQTarget` is `BKCharIso` to some state in
`pQOut[0..lenQ)`. Returns `1` iff both hold. -/
wram_def zetaCheckWQ (sliceEqP findBKP : ℕ)
    (tw, W, ell, qW, pWOut, pQOut, lenQ, pTarget, pInsScr) {
  wW := (ell + 1) * (ell + 1)
  eqW := sliceEqP(pWOut, 0, pTarget + 3, 0, wW)
  ans := 0
  if eqW == 1 {
    ans := findBKP(pQOut, lenQ, pTarget + 3 + wW, tw, W, qW, pInsScr)
  }
  return ans
}

structure ZetaCheckWQIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  X : Finset ℕ
  Wcand : Finset (Sym2 ℕ)
  qsOut : List (BKState tw W)
  target : ZetaEntry tw W
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaCheckWQSpec (ws : ℕ) : Spec ZetaCheckWQIn where
  pre := fun d args =>
    ⨆ (pWOut : ℕ) (pQOut : ℕ) (pTarget : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pWOut, pQOut, d.qsOut.length, pTarget, pInsScr] ∧
        d.X.card ≤ B ∧ d.Wcand ⊆ pairFinset d.X ∧ d.target.2.2.1 ⊆ pairFinset d.X ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.qsOut.length * qW + zetaEntryWords d.tw d.W d.ell + zetaInsScrWords d.tw d.W +
          B * B + 128 < 2 ^ ws⌝ *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.Wcand⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W d.qsOut) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args ans =>
    ⨆ (pWOut : ℕ) (pQOut : ℕ) (pTarget : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, qW, pWOut, pQOut, d.qsOut.length, pTarget, pInsScr] ∧
        ans = if d.Wcand = d.target.2.2.1 ∧ ∃ q ∈ d.qsOut, BKCharIso q d.target.2.2.2 then 1 else 0⌝ *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.Wcand⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W d.qsOut) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

lemma encodeClAdj_eq_iff_edges {B : ℕ} {X : Finset ℕ} {W1 W2 : Finset (Sym2 ℕ)}
    (hX : X.card ≤ B) (h1 : W1 ⊆ pairFinset X) (h2 : W2 ⊆ pairFinset X) :
    encodeClAdj B ⟨X, W1⟩ = encodeClAdj B ⟨X, W2⟩ ↔ W1 = W2 := by
  constructor
  · intro heq
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u ≠ v ∧ u ∈ X ∧ v ∈ X
      · rcases huv with ⟨hne, hu, hv⟩
        wr_set xs := X.sort (· ≤ ·)
        have hlen : xs.length = X.card := Finset.length_sort _
        have hu_l : u ∈ xs := (Finset.mem_sort _).mpr hu
        have hv_l : v ∈ xs := (Finset.mem_sort _).mpr hv
        let i := xs.idxOf u
        let j := xs.idxOf v
        have hi : i < X.card := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hu_l
        have hj : j < X.card := by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr hv_l
        have hgi : xs.getD i 0 = u := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_idxOf _
        have hgj : xs.getD j 0 = v := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_idxOf _
        have hij : i ≠ j := fun h => hne (by rw [← hgi, ← hgj, h])
        have h1' := encodeClAdj_eq_edgeRel (M := B) (H := ⟨X, W1⟩) hX
        have h2' := encodeClAdj_eq_edgeRel (M := B) (H := ⟨X, W2⟩) hX
        rw [h1', h2'] at heq
        have hidx : i * B + j < B * B := by
          have : (i + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hget := congrArg (fun l : List ℕ => l.getD (i * B + j) 0) heq
        have hb1 := encodeBoolMat_getElem (N := B) (i := i) (j := j) (by wr_omega) (by wr_omega) (edgeRel X W1)
        have hb2 := encodeBoolMat_getElem (N := B) (i := i) (j := j) (by wr_omega) (by wr_omega) (edgeRel X W2)
        rw [List.getD_eq_getElem _ _ (by rw [encodeBoolMat_length]; exact hidx),
            List.getD_eq_getElem _ _ (by rw [encodeBoolMat_length]; exact hidx),
            hb1, hb2] at hget
        have hrel : edgeRel X W1 i j = edgeRel X W2 i j := by
          cases hA : edgeRel X W1 i j <;> cases hB : edgeRel X W2 i j <;> simp [hA, hB] at hget ⊢
        simp only [edgeRel, hi, hj, true_and, decide_eq_decide] at hrel
        dsimp only [xs] at hgi hgj
        simp only [List.getD_eq_getElem?_getD] at hgi hgj
        simpa [hij, hgi, hgj] using hrel
      · constructor
        · intro hm; exact absurd (mem_pairFinset_iff.mp (h1 hm)) huv
        · intro hm; exact absurd (mem_pairFinset_iff.mp (h2 hm)) huv
  · intro heq; rw [heq]

theorem zetaCheckWQ_meets {ws : ℕ} {prog : Program} {f sliceEqP findBKP : ℕ}
    {Kseq Kfind : ℕ}
    (hf : prog.procs[f]? = some (zetaCheckWQ sliceEqP findBKP))
    (hseq : Meets ws prog sliceEqP ((sliceEqualSpec ws).withCost fun x _ => Kseq * (x.2.2.2.2 + 1)))
    (hfind : Meets ws prog findBKP ((zetaFindBKStateSpec ws).withCost fun ⟨tw, W, qs, _⟩ _ =>
      Kfind * (qs.length * (zetaIsoCost tw W + 1) + 1))) :
    Meets ws prog f ((zetaCheckWQSpec ws).withCost fun d _ =>
      Kseq * ((d.ell + 1) * (d.ell + 1) + 1) +
      Kfind * (d.qsOut.length * (zetaIsoCost d.tw d.W + 1) + 1) + 80) := by
  sep_enter d with hXleB hW1 hW2 hpIns_ws hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_def : zetaEntryWords d.tw d.W d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W := rfl
  have hpT_end : pTarget + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.X d.target ≠ [] →
        pTarget + (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen, hZ_def]; wr_omega))
    rwa [hlen] at this
  have hB_ws : d.ell + 1 < 2 ^ ws := by have := Nat.le_mul_self (d.ell + 1); wr_omega
  have hW1_len : (encodeClAdj (d.ell + 1) ⟨d.X, d.Wcand⟩).length = (d.ell + 1) * (d.ell + 1) :=
    encodeClAdj_length (d.ell + 1) _
  have hW2_len : (encodeClAdj (d.ell + 1) ⟨d.X, d.target.2.2.1⟩).length = (d.ell + 1) * (d.ell + 1) :=
    encodeClAdj_length (d.ell + 1) _
  have hqW_pos : 1 ≤ bkStateWords d.tw d.W := by unfold bkStateWords; wr_omega
  have hqW_le : bkStateWords d.tw d.W ≤ zetaEntryWords d.tw d.W d.ell := by rw [hZ_def]; wr_omega
  sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.X) (e := d.target) pTarget)
  sep_step -- wW := (ell + 1) * (ell + 1)
  subst wW
  sep_step from (encodeClAdj (d.ell + 1) ⟨d.X, d.Wcand⟩, 0,
      encodeClAdj (d.ell + 1) ⟨d.X, d.target.2.2.1⟩, 0, (d.ell + 1) * (d.ell + 1))
  have heqW_val : eqW = if d.Wcand = d.target.2.2.1 then 1 else 0 := by
    rw [heqW, List.drop_zero, List.drop_zero,
        List.take_of_length_le (by rw [hW1_len]), List.take_of_length_le (by rw [hW2_len])]
    simp only [encodeClAdj_eq_iff_edges hXleB hW1 hW2]
  sep_step -- ans := 0
  sep_step -- if eqW == 1
  · have hWeq : d.Wcand = d.target.2.2.1 := by
      by_contra hne; simp [hne] at heqW_val; wr_omega
    sep_step from (⟨d.tw, d.W, d.qsOut, d.target.2.2.2⟩ :
      Σ tw W : ℕ, List (BKState tw W) × BKState tw W)
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
        (adh := d.X) (e := d.target) pTarget).symm
    have hans_eq : ans = if d.Wcand = d.target.2.2.1 ∧ ∃ q ∈ d.qsOut, BKCharIso q d.target.2.2.2 then 1 else 0 := by
      rw [hans]; simp [hWeq]
    sep_step -- return ans
  · have hWne : d.Wcand ≠ d.target.2.2.1 := fun h => by simp [h] at heqW_val; wr_omega
    sep_step -- skip
    sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
        (adh := d.X) (e := d.target) pTarget).symm
    have hans_eq : (0 : ℕ) = if d.Wcand = d.target.2.2.1 ∧ ∃ q ∈ d.qsOut, BKCharIso q d.target.2.2.2 then 1 else 0 := by
      simp [hWne]
    sep_step -- return ans

/-- Cost helper for `zetaCheckWQ` bounded by `bkMaxStates`. -/
def zetaCheckWQCost (tw W ell : ℕ) : ℕ :=
  (ell + 1) * (ell + 1) + bkMaxStates tw W * (zetaIsoCost tw W + 1) + 1

/-! ### 2.1 `zetaTraceAppCheck` & `zetaTraceApp` -/

/-- Evaluates one appendix representative `pE` and tests whether it matches `pTarget`. -/
wram_def zetaTraceAppCheck (evalAppP checkWQP : ℕ)
    (tw, W, ell, M, qW, L, pE, pAdhX, kX, depU, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  sT := mem[pTarget]
  hT := mem[pTarget + 1]
  lT := mem[pTarget + 2]
  d0 := mem[pE]
  kH := mem[pE + 1]
  s := kH - kX
  dVal := d0 + depU * s
  dh := dVal / L
  dl := dVal % L
  ok := 0
  if s == sT {
    if dh == hT {
      if dl == lT {
        lenQ := evalAppP(tw, W, ell, pE + 2, kH, pE + 2 + M, M, pAdhX, kX, pWOut, pQOut, pEvalScr)
        ok := checkWQP(tw, W, ell, qW, pWOut, pQOut, lenQ, pTarget, pInsScr)
      }
    }
  }
  return ok
}

structure ZetaTraceAppCheckIn where
  tw : ℕ
  W : ℕ
  c : ℕ
  ell : ℕ
  X : Finset ℕ
  depU : ℕ
  q_i : ℕ × FinGraph
  target : ZetaEntry tw W
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceAppCheckSpec (ws : ℕ) : Spec ZetaTraceAppCheckIn where
  pre := fun d args =>
    ⨆ (pE : ℕ) (pAdhX : ℕ) (pTarget : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, M, qW, d.L, pE, pAdhX, d.X.card, d.depU, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.X.card ≤ B ∧ M ≤ d.W + 1 ∧
        ClEntryValid d.c d.ell d.X d.q_i ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.q_i.1 + d.depU * (d.q_i.2.verts.card - d.X.card) < 2 ^ ws ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        d.capOut * qW + zetaEvalScrWords d.tw d.W + zetaInsScrWords d.tw d.W +
          zetaEntryWords d.tw d.W d.ell + M * M + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pE (encodeClEntry d.c d.ell d.q_i) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args ok =>
    ⨆ (pE : ℕ) (pAdhX : ℕ) (pTarget : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let M := clMaxVerts d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.ell, M, qW, d.L, pE, pAdhX, d.X.card, d.depU, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        ok = if ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target then 1 else 0⌝ *
      Assn.list pE (encodeClEntry d.c d.ell d.q_i) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

theorem zetaTraceAppCheck_meets {ws : ℕ} {prog : Program} {f evalAppP checkWQP : ℕ}
    {Teval Tchk : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceAppCheck evalAppP checkWQP))
    (heval : Meets ws prog evalAppP ((zetaEvalAppOneSpec ws).withCost fun d _ => Teval d.tw d.W d.ell))
    (hchk : Meets ws prog checkWQP ((zetaCheckWQSpec ws).withCost fun d _ =>
      if d.qsOut.length ≤ bkMaxStates d.tw d.W then Tchk d.tw d.W d.ell
      else Tchk d.tw d.W d.ell + d.qsOut.length * Tchk d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceAppCheckSpec ws).withCost fun d _ =>
      Teval d.tw d.W d.ell + Tchk d.tw d.W d.ell + 120) := by
  sep_enter d with hXleB hMW hqi_val htW hcapOut hdep_ws hpIns_ws hws
  have hqi_can : d.q_i.2.IsCanonical := hqi_val.1
  have hqi_sub : d.X ⊆ d.q_i.2.verts := hqi_val.2.1
  have hqi_card : d.q_i.2.verts.card ≤ clMaxVerts d.c d.ell := clEntryValid_card_le hXleB hqi_val
  have hX_le_kH : d.X.card ≤ d.q_i.2.verts.card := Finset.card_le_card hqi_sub
  have hqi_W1 : d.q_i.2.verts.card ≤ d.W + 1 := le_trans hqi_card hMW
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hZ_def : zetaEntryWords d.tw d.W d.ell =
      3 + (d.ell + 1) * (d.ell + 1) + bkStateWords d.tw d.W := rfl
  have hpT_end : pTarget + zetaEntryWords d.tw d.W d.ell ≤ 2 ^ ws := by
    have hlen : (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length =
        zetaEntryWords d.tw d.W d.ell :=
      encodeZetaEntry_length
    have := ‹encodeZetaEntry d.L d.tw d.W d.ell d.X d.target ≠ [] →
        pTarget + (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen, hZ_def]; wr_omega))
    rwa [hlen] at this
  have hpE_end : pE + clEntryWords d.c d.ell ≤ 2 ^ ws := by
    have hlen := encodeClEntry_length (c := d.c) (ell := d.ell) hqi_card
    have := ‹encodeClEntry d.c d.ell d.q_i ≠ [] → pE + (encodeClEntry d.c d.ell d.q_i).length ≤ 2 ^ ws›
      (List.ne_nil_of_length_pos (by rw [hlen]; exact clEntryWords_pos d.c d.ell))
    rwa [hlen] at this
  have hpE_2M : pE + 2 + clMaxVerts d.c d.ell < 2 ^ ws := by
    have hM2 : 1 ≤ clMaxVerts d.c d.ell * clMaxVerts d.c d.ell :=
      Nat.mul_pos (by unfold clMaxVerts; wr_omega) (by unfold clMaxVerts; wr_omega)
    have hE_def : clEntryWords d.c d.ell = 2 + clMaxVerts d.c d.ell + clMaxVerts d.c d.ell * clMaxVerts d.c d.ell := rfl
    wr_omega
  sep_apply (Assn.mul_le_mul_of_le
    (le_of_eq (assn_encodeClEntry_split pE hqi_card))
    (le_of_eq
        (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell) (adh := d.X)
            (e := d.target) pTarget)))
  sep_step -- sT := mem[pTarget]
  sep_step -- hT := mem[pTarget + 1]
  sep_step -- lT := mem[pTarget + 2]
  sep_step -- d0 := mem[pE]
  sep_step -- kH := mem[pE + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hsT hhT hlT hd0 hkH
  subst sT; subst hT; subst lT; subst d0; subst kH
  sep_step -- s := kH - kX
  subst s
  sep_step -- dVal := d0 + depU * s
  subst dVal
  sep_step -- dh := dVal / L
  subst dh
  sep_step -- dl := dVal % L
  subst dl
  sep_step -- ok := 0
  sep_apply (assn_encodeZetaEntry_split (L := d.L) (tw := d.tw) (W := d.W) (ell := d.ell)
      (adh := d.X) (e := d.target) pTarget).symm
  sep_step -- if s == sT
  · sep_step -- if dh == hT
    · sep_step -- if dl == lT
      · have hd_eq := (zetaDigits_eq_iff d.L _ _).mp ⟨hcond_1, hcond_2⟩
        sep_step -- seq
        sep_step from (⟨d.tw, d.W, d.ell, clMaxVerts d.c d.ell, d.q_i.2, d.X, d.capOut⟩ :
          ZetaEvalAppOneIn)
        have hqs_rep := ‹∀ hsub : d.X ⊆ d.q_i.2.verts, BKStateSetRep qsOut _› hqi_sub
        have hqs_max : qsOut.length ≤ bkMaxStates d.tw d.W := bkStateSetRep_length_le hqs_rep
        have hqs_cap : qsOut.length ≤ d.capOut := le_trans hqs_max hcapOut
        have hqs_ws : qsOut.length * bkStateWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
            zetaInsScrWords d.tw d.W + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
          have := Nat.mul_le_mul_right (bkStateWords d.tw d.W) hqs_cap; wr_omega
        have hW_sub : d.q_i.2.edges ∩ pairFinset d.X ⊆ pairFinset d.X := Finset.inter_subset_right
        sep_step from (⟨d.tw, d.W, d.ell, d.X, d.q_i.2.edges ∩ pairFinset d.X, qsOut, d.target,
          d.L⟩ : ZetaCheckWQIn)
        sep_apply (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le
            (le_of_eq (assn_encodeClEntry_split pE hqi_card).symm)
            (Assn.list_le_block (a := pWOut) (encodeClAdj_length (d.ell + 1) _)))
          (repack_pQOut_tr pQOut d.capOut hqs_cap))
        have hiff : (d.q_i.2.edges ∩ pairFinset d.X = d.target.2.2.1 ∧
            ∃ q ∈ qsOut, BKCharIso q d.target.2.2.2) ↔
            ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target := by
          constructor
          · rintro ⟨hWe, q, hq, hi⟩
            obtain ⟨q', hq', hi'⟩ := hqs_rep.1 q hq
            exact ⟨hqi_sub, hcond, hd_eq, hWe, q', hq', bkCharIso_trans (bkCharIso_symm hi') hi⟩
          · rintro ⟨_, _, _, hWe, q', hq', hi⟩
            obtain ⟨q, hq, hi'⟩ := hqs_rep.2.1 q' hq'
            exact ⟨hWe, q, hq, bkCharIso_trans hi' hi⟩
        have hok_eq : ok = if ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target then 1 else 0 := by
          rw [hok]; simp only [hiff]
        simp only [hqs_max, ↓reduceIte]
        sep_step -- return ok
      · sep_step -- skip
        sep_apply (assn_encodeClEntry_split pE hqi_card).symm
        have hnot : ¬ ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target := by
          rintro ⟨_, _, hd, _, _⟩; exact hcond_2 (by rw [hd])
        have hok_eq : (0 : ℕ) =
            if ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target then 1 else 0 := by
          simp [hnot]
        sep_step -- return ok
    · sep_step -- skip
      sep_apply (assn_encodeClEntry_split pE hqi_card).symm
      have hnot : ¬ ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target := by
        rintro ⟨_, _, hd, _, _⟩; exact hcond_1 (by rw [hd])
      have hok_eq : (0 : ℕ) = if ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target then 1 else 0 := by
        simp [hnot]
      sep_step -- return ok
  · sep_step -- skip
    sep_apply (assn_encodeClEntry_split pE hqi_card).symm
    have hnot : ¬ ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target := by
      rintro ⟨_, hs, _, _, _⟩; exact hcond hs
    have hok_eq : (0 : ℕ) = if ZetaAppMatch d.tw d.W d.depU d.X d.q_i d.target then 1 else 0 := by
      simp [hnot]
    sep_step -- return ok

/-- Scans appendix closure row `pClRow` for the first representative matching `pTarget`, returning
its index `best < len` (or `len` if none matches). -/
wram_def zetaTraceApp (checkAppP : ℕ)
    (tw, W, c, ell, E, qW, L, pClRow, pAdhX, kX, depU, pTarget, pWOut, pQOut, pEvalScr, pInsScr) {
  M := c + ell + 1
  len := mem[pClRow]
  best := len
  i := 0
  while i < len {
    if best == len {
      pE := pClRow + 1 + i * E
      ok := checkAppP(tw, W, ell, M, qW, L, pE, pAdhX, kX, depU, pTarget, pWOut, pQOut, pEvalScr,
        pInsScr)
      if ok == 1 {
        best := i
      }
    }
    i := i + 1
  }
  return best
}

structure ZetaTraceAppIn where
  tw : ℕ
  W : ℕ
  c : ℕ
  ell : ℕ
  X : Finset ℕ
  depU : ℕ
  R : ClosureState
  clRow : List ℕ
  target : ZetaEntry tw W
  capOut : ℕ
  /-- The base of the two digits of the depth sums. -/
  L : ℕ

noncomputable def zetaTraceAppSpec (ws : ℕ) : Spec ZetaTraceAppIn where
  pre := fun d args =>
    ⨆ (pClRow : ℕ) (pAdhX : ℕ) (pTarget : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ),
      let B := d.ell + 1
      let E := clEntryWords d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.c, d.ell, E, qW, d.L, pClRow, pAdhX, d.X.card, d.depU, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        d.X.card ≤ B ∧ clMaxVerts d.c d.ell ≤ d.W + 1 ∧
        clStateRowRep d.c d.ell d.X d.R d.clRow ∧
        d.target.2.2.1 ⊆ pairFinset d.X ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        (∀ q ∈ d.R, q.1 + d.depU * (q.2.verts.card - d.X.card) < 2 ^ ws) ∧
        pInsScr + zetaInsScrWords d.tw d.W < 2 ^ ws ∧
        clStateRowWords d.c d.ell + d.capOut * qW + zetaEvalScrWords d.tw d.W +
          zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell + B * B + 256 < 2 ^ ws⌝ *
      Assn.list pClRow d.clRow *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)
  post := fun d args best =>
    ⨆ (pClRow : ℕ) (pAdhX : ℕ) (pTarget : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pEvalScr : ℕ) (pInsScr : ℕ)
      (qs : List (ℕ × FinGraph)),
      let B := d.ell + 1
      let E := clEntryWords d.c d.ell
      let qW := bkStateWords d.tw d.W
      ⌜args = [d.tw, d.W, d.c, d.ell, E, qW, d.L, pClRow, pAdhX, d.X.card, d.depU, pTarget,
          pWOut, pQOut, pEvalScr, pInsScr] ∧
        ClStateRep d.c d.ell d.X qs d.R ∧
        d.clRow.getD 0 0 = qs.length ∧
        (d.clRow.drop 1).take (qs.length * E) = encodeClState d.c d.ell qs ∧
        best ≤ qs.length ∧
        ((∃ q ∈ d.R, ZetaAppMatch d.tw d.W d.depU d.X q d.target) →
          ∃ hlt : best < qs.length, ZetaAppMatch d.tw d.W d.depU d.X (qs[best]'hlt) d.target)⌝ *
      Assn.list pClRow d.clRow *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * qW) *
      Assn.block pEvalScr (zetaEvalScrWords d.tw d.W) *
      Assn.block pInsScr (zetaInsScrWords d.tw d.W)

private irreducible_def TraceAppLoopInv (d : ZetaTraceAppIn) (qs : List (ℕ × FinGraph))
    (i best : ℕ) : Prop :=
  i ≤ qs.length ∧ best ≤ qs.length ∧
  (best < qs.length → ∃ hlt : best < qs.length, ZetaAppMatch d.tw d.W d.depU d.X (qs[best]'hlt) d.target) ∧
  (best = qs.length → ∀ j (hj : j < qs.length), j < i → ¬ ZetaAppMatch d.tw d.W d.depU d.X (qs[j]'hj) d.target)

theorem zetaTraceApp_meets {ws : ℕ} {prog : Program} {f checkAppP : ℕ}
    {TchkApp : ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaTraceApp checkAppP))
    (hchk : Meets ws prog checkAppP ((zetaTraceAppCheckSpec ws).withCost fun d _ =>
      TchkApp d.tw d.W d.ell)) :
    Meets ws prog f ((zetaTraceAppSpec ws).withCost fun d _ =>
      clMaxStates d.c d.ell * (TchkApp d.tw d.W d.ell + 80) + 100) := by
  sep_enter d with hXleB hMW hclRow htW hcapOut hdep_ws hpIns_ws hws
  rcases hclRow with ⟨qs, hqs_rep, hrow_len, h0, htake⟩
  have hqlen : qs.length ≤ clMaxStates d.c d.ell := clStateRep_length_le hXleB hqs_rep
  have hcard_all : ∀ q ∈ qs, q.2.verts.card ≤ clMaxVerts d.c d.ell :=
    fun q hq => clEntryValid_card_le hXleB (hqs_rep.2.2 q hq)
  have henc_len : (encodeClState d.c d.ell qs).length = qs.length * clEntryWords d.c d.ell :=
    encodeClState_length hcard_all
  have hcl_split : Assn.list pClRow d.clRow =
      Assn.list pClRow [qs.length] *
      Assn.list (pClRow + 1) (encodeClState d.c d.ell qs) *
      Assn.list (pClRow + 1 + qs.length * clEntryWords d.c d.ell)
        ((d.clRow.drop 1).drop (qs.length * clEntryWords d.c d.ell)) := by
    have hrow_pos : 0 < d.clRow.length := by rw [hrow_len]; have := clStateRowWords_ge_two d.c d.ell; wr_omega
    have hrow_eq : d.clRow = [qs.length] ++ encodeClState d.c d.ell qs ++
        (d.clRow.drop 1).drop (qs.length * clEntryWords d.c d.ell) := by
      have h1 : d.clRow = [d.clRow.getD 0 0] ++ d.clRow.drop 1 := by
        cases h : d.clRow with
        | nil => simp [h] at hrow_pos
        | cons a t => simp
      rw [h0] at h1
      conv_lhs => rw [h1, ← List.take_append_drop (qs.length * clEntryWords d.c d.ell) (d.clRow.drop 1), htake]
      simp
    conv_lhs => rw [hrow_eq]
    rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, henc_len, Nat.add_assoc]
  sep_apply hcl_split
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hE_pos : 1 ≤ clEntryWords d.c d.ell := clEntryWords_pos d.c d.ell
  have hpCl_end : pClRow + 1 + qs.length * clEntryWords d.c d.ell ≤ 2 ^ ws := by
    by_cases hq0 : qs.length = 0
    · have := ‹([qs.length] : List ℕ) ≠ [] → pClRow + ([qs.length] : List ℕ).length ≤ 2 ^ ws› (by simp)
      simp only [List.length_singleton, hq0, Nat.zero_mul, Nat.add_zero] at this ⊢; exact this
    · have := ‹encodeClState d.c d.ell qs ≠ [] → pClRow + 1 + (encodeClState d.c d.ell qs).length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by rw [henc_len]; exact Nat.mul_pos (by wr_omega) hE_pos))
      rwa [henc_len] at this
  have hM_eq : d.c + d.ell + 1 = clMaxVerts d.c d.ell := rfl
  have hM2_le : clMaxVerts d.c d.ell * clMaxVerts d.c d.ell ≤ clStateRowWords d.c d.ell := by
    have h1 : 1 ≤ clMaxStates d.c d.ell := by
      unfold clMaxStates; exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by wr_omega))
    have hE_le : clEntryWords d.c d.ell ≤ clStateRowWords d.c d.ell := by
      unfold clStateRowWords
      have := Nat.mul_le_mul_right (clEntryWords d.c d.ell) h1; wr_omega
    have hE_def : clEntryWords d.c d.ell = 2 + clMaxVerts d.c d.ell + clMaxVerts d.c d.ell * clMaxVerts d.c d.ell := rfl
    wr_omega
  have hM_ws : d.c + d.ell + 1 < 2 ^ ws := by
    have : clMaxVerts d.c d.ell ≤ clMaxVerts d.c d.ell * clMaxVerts d.c d.ell := Nat.le_mul_self _
    rw [hM_eq]; wr_omega
  have hws_chk : d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W +
      zetaInsScrWords d.tw d.W + zetaEntryWords d.tw d.W d.ell +
      clMaxVerts d.c d.ell * clMaxVerts d.c d.ell + (d.ell + 1) * (d.ell + 1) + 256 < 2 ^ ws := by wr_omega
  sep_step -- M := c + ell + 1
  rw [hM_eq] at hM; subst M
  sep_step -- len := mem[pClRow]
  dsimp only [List.getElem_cons_zero] at hlen; subst hlen
  sep_step -- best := len
  sep_step -- i := 0
  wr_set stepC := TchkApp d.tw d.W d.ell + 80
  have hcr_init : (qs.length : ℤ) * (stepC : ℤ) ≤ (clMaxStates d.c d.ell : ℤ) * (stepC : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right stepC hqlen
  have hinv0 : TraceAppLoopInv d qs 0 qs.length := by
    rw [TraceAppLoopInv_def]; exact ⟨Nat.zero_le _, le_rfl, fun h => by wr_omega, fun _ _ _ hj => by wr_omega⟩
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.tw, d.W, d.c, d.ell, clEntryWords d.c d.ell, bkStateWords d.tw d.W, d.L,
        pClRow, pAdhX, d.X.card, d.depU, pTarget, pWOut, pQOut, pEvalScr, pInsScr,
        clMaxVerts d.c d.ell, qs.length, st.2.1, st.1, st.2.2.1, st.2.2.2],
      TraceAppLoopInv d qs st.1 st.2.1,
      (qs.length - st.1) * stepC + 16,
      [Assn.list pClRow [qs.length],
       Assn.list (pClRow + 1) (encodeClState d.c d.ell qs),
       Assn.list (pClRow + 1 + qs.length * clEntryWords d.c d.ell)
         ((d.clRow.drop 1).drop (qs.length * clEntryWords d.c d.ell)),
       Assn.list pAdhX (d.X.sort (· ≤ ·)),
       Assn.list pTarget (encodeZetaEntry d.L d.tw d.W d.ell d.X d.target),
       Assn.block pWOut ((d.ell + 1) * (d.ell + 1)),
       Assn.block pQOut (d.capOut * bkStateWords d.tw d.W),
       Assn.block pEvalScr (zetaEvalScrWords d.tw d.W),
       Assn.block pInsScr (zetaInsScrWords d.tw d.W)]⟩ : SInv))
    (fun st => qs.length - st.1)
    from (0, qs.length, 0, 0)
    with ⟨i, best, pE0, ok0⟩
  · rw [TraceAppLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hb_le, hb_yes, hb_no⟩
    have hi_lt : i < qs.length := by wr_omega
    have hstep_split : ((qs.length : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((qs.length : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- seq
    sep_step -- if best == len
    · have hpEi : pClRow + 1 + i * clEntryWords d.c d.ell < 2 ^ ws := by
        have hmul : (i + 1) * clEntryWords d.c d.ell ≤ qs.length * clEntryWords d.c d.ell :=
          Nat.mul_le_mul_right _ hi_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
      sep_step -- seq
      sep_step -- pE := pClRow + 1 + i * E
      subst pE
      sep_apply (assn_encodeClState_split_at (pClRow + 1) hXleB hqs_rep.2.2 hi_lt)
      have hqi_mem : qs[i]'hi_lt ∈ qs := List.getElem_mem hi_lt
      have hqi_val : ClEntryValid d.c d.ell d.X (qs[i]'hi_lt) := hqs_rep.2.2 _ hqi_mem
      have hqi_dep : (qs[i]'hi_lt).1 + d.depU * ((qs[i]'hi_lt).2.verts.card - d.X.card) < 2 ^ ws :=
        hdep_ws _ ((hqs_rep.2.1 _).mp hqi_mem)
      sep_step from (⟨d.tw, d.W, d.c, d.ell, d.X, d.depU, qs[i]'hi_lt, d.target, d.capOut,
        d.L⟩ : ZetaTraceAppCheckIn)
      sep_apply (assn_encodeClState_split_at (pClRow + 1) hXleB hqs_rep.2.2 hi_lt).symm
      sep_step -- if ok == 1
      · have hm_i : ZetaAppMatch d.tw d.W d.depU d.X (qs[i]'hi_lt) d.target := by
          by_contra hnot; simp [hnot] at hok; wr_omega
        have hinv' : TraceAppLoopInv d qs (i + 1) i := by
          rw [TraceAppLoopInv_def]
          exact ⟨by wr_omega, by wr_omega, fun _ => ⟨hi_lt, hm_i⟩, fun h => by wr_omega⟩
        sep_step -- best := i
        sep_step -- i := i + 1
      · have hnm_i : ¬ ZetaAppMatch d.tw d.W d.depU d.X (qs[i]'hi_lt) d.target := by
          intro hm; simp [hm] at hok; wr_omega
        have hinv' : TraceAppLoopInv d qs (i + 1) best := by
          rw [TraceAppLoopInv_def]
          refine ⟨by wr_omega, hb_le, hb_yes, fun heq j hj hjlt => ?_⟩
          by_cases hji : j < i
          · exact hb_no heq j hj hji
          · have hjeq : j = i := by wr_omega
            subst hjeq; exact hnm_i
        sep_step -- skip
        sep_step -- i := i + 1
    · have hinv' : TraceAppLoopInv d qs (i + 1) best := by
        rw [TraceAppLoopInv_def]
        exact ⟨by wr_omega, hb_le, hb_yes, fun heq => absurd heq hcond_1⟩
      sep_step -- skip
      sep_step -- i := i + 1
  · rw [TraceAppLoopInv_def] at hinv; rcases hinv with ⟨hi_le, hb_le, hb_yes, hb_no⟩
    have hi_eq : i = qs.length := by wr_omega
    subst hi_eq
    sep_apply hcl_split.symm
    have hpost_ex : (∃ q ∈ d.R, ZetaAppMatch d.tw d.W d.depU d.X q d.target) →
        ∃ hlt : best < qs.length, ZetaAppMatch d.tw d.W d.depU d.X (qs[best]'hlt) d.target := by
      rintro ⟨q, hqR, hm⟩
      by_cases hlt : best < qs.length
      · exact hb_yes hlt
      · have heq : best = qs.length := by wr_omega
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hqs_rep.2.1 q).mpr hqR)
        exact absurd hm (hb_no heq j hj hj)
    sep_step -- return best
    have hcr : (0 : ℤ) ≤ ((qs.length : ℤ) - (qs.length : ℤ)) * (stepC : ℤ) + 16 - 6 := by wr_omega
    refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc hcr) le_rfl) ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (le_iSup_of_le pClRow <| le_iSup_of_le pAdhX <| le_iSup_of_le pTarget <|
        le_iSup_of_le pWOut <| le_iSup_of_le pQOut <| le_iSup_of_le pEvalScr <|
        le_iSup_of_le pInsScr <| le_iSup_of_le qs le_rfl) le_rfl)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have hrew : (⌜True ∧
        ClStateRep d.c d.ell d.X qs d.R ∧ d.clRow.getD 0 0 = qs.length ∧
        (d.clRow.drop 1).take (qs.length * clEntryWords d.c d.ell) = encodeClState d.c d.ell qs ∧
        best ≤ qs.length ∧
        ((∃ q ∈ d.R, ZetaAppMatch d.tw d.W d.depU d.X q d.target) →
          ∃ hlt : best < qs.length, ZetaAppMatch d.tw d.W d.depU d.X (qs[best]'hlt) d.target)⌝ : Assn) = 1 := by
      rw [← Assn.pure_true]; congr 1
      exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, hqs_rep, h0, htake, hb_le, hpost_ex⟩⟩
    rw [hrew, one_mul]; exact le_of_eq (by ac_rfl)
  · simp only [Nat.cast_zero, sub_zero]; push_cast; wr_linarith

end ZetaTraceMatchers

end MinorDecomp.Dyn
