module

public import MinorDecomp.Dyn.WramDynInitHdr
public import MinorDecomp.Dyn.WramDynInitArrays

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Context, Array, and Automaton-Rebuild Setup Helpers for `dynInit`

Provides three deterministic, parameter-free Word-RAM procedures called by `dynInit` after the
36-word `DynHdr` has been written:
* `dynInitCtxs`: writes `pClCtx = [cCl, ell]` and `pWitCtx = witCtxList ell n numColors emptyColorMask A`
  (copying the compiled transition table from `pDeltaSrc`).
* `dynInitEmptyArrays`: initializes the empty binary heap tree (`tdInitEmptyTree`), fills retired
  parent slots with `cap`, initializes tree statistics (`tdInitEmptyStats`), and builds the free-ID
  stack (`dynInitFreeStack`).
* `dynInitRunRebuilds`: builds `initRevOrder m0` after the zero scratch prefix `pScr + n + cap`,
  runs `clRebP` (closure bottom-up rebuild) and `witRebP` (witness bottom-up rebuild), and returns
  the rebuilt `height`, `size`, `cmp`, `clState`, and `witState` arrays with exact `emptyHeapAT n`
  automaton states.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

/-! ## Section 1: Context Initializer (`dynInitCtxs`) -/

section InitCtxs

/-- Writes `pClCtx[0..2) := [cCl, ell]` and `pWitCtx[0..8 + n + dLen)` to `witCtxList` for
`ColoredGraph.empty`, copying the `dLen`-word transition table from `pDeltaSrc`. -/
wram_def dynInitCtxs (powP copyP : ℕ) (b, qInit, pDeltaSrc) {
  vN := mem[b]
  vNumC := mem[b + 2]
  vEll := mem[b + 3]
  vB := mem[b + 4]
  vCCl := mem[b + 5]
  vQ := mem[b + 14]
  vPClCtx := mem[b + 28]
  vPWitCtx := mem[b + 29]
  mem[vPClCtx] := vCCl
  mem[vPClCtx + 1] := vEll
  vPCol := powP(vB, vB)
  vP3B := powP(3, vB)
  vP2C := powP(2, vNumC)
  vSig := vP3B + 1 + vB * vP2C + vB * vB
  vDLen := ((vSig * 2) * vQ) * vQ
  mem[vPWitCtx] := vEll
  mem[vPWitCtx + 1] := vN
  mem[vPWitCtx + 2] := vNumC
  mem[vPWitCtx + 3] := vQ
  mem[vPWitCtx + 4] := qInit
  mem[vPWitCtx + 5] := vPCol
  mem[vPWitCtx + 6] := vP3B
  mem[vPWitCtx + 7] := vP2C
  vTmp := copyP(pDeltaSrc, vPWitCtx + 8 + vN, vDLen)
  return 0
}

/-- Input bundle for `dynInitCtxs`. -/
structure DynInitCtxsIn where
  numColors : ℕ
  M : ℕ
  k : ℕ
  n : ℕ
  φ : MSO2Formula numColors
  h : DynHdr

def dynInitCtxsSpec (ws : ℕ) : Spec DynInitCtxsIn where
  pre := fun d args =>
    ⨆ (b : ℕ) (pDeltaSrc : ℕ),
      let ell := dynEllAut d.k
      let A := witnessDTA ell d.numColors d.φ
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      let Q := A.numStates
      ⌜args = [b, A.init.1, pDeltaSrc] ∧
        d.h.ParamsMatch d.M d.k d.numColors Q d.n ∧
        d.h.pWitCtx + (8 + d.n + σ * 2 * Q * Q) + d.h.Swit + 2 ^ d.numColors + 3 ^ d.h.B +
          σ * 2 * Q * Q + 64 < 2 ^ ws⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pClCtx (List.replicate 2 0) *
      Assn.list d.h.pWitCtx (List.replicate (8 + d.n + σ * 2 * Q * Q) 0) *
      Assn.list pDeltaSrc (encodeWitDelta A)
  post := fun d args o =>
    ⨆ (b : ℕ) (pDeltaSrc : ℕ),
      let ell := dynEllAut d.k
      let A := witnessDTA ell d.numColors d.φ
      ⌜args = [b, A.init.1, pDeltaSrc] ∧ o = 0⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pClCtx [d.h.cCl, d.h.ell_aut] *
      Assn.list d.h.pWitCtx (witCtxList ell d.n d.numColors (ColoredGraph.empty d.numColors d.n).colorMask A) *
      Assn.list pDeltaSrc (encodeWitDelta A)

private lemma packColorBits_false : ∀ k, packColorBits (fun _ : Fin k => false) = 0
  | 0 => rfl
  | k + 1 => by simp [packColorBits, packColorBits_false k]

private lemma emptyColorMask_map_eq (numColors n : ℕ) :
    ((List.range n).map fun v => ((ColoredGraph.empty numColors n).colorMask v).1) =
      List.replicate n 0 := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    simp [ColoredGraph.colorMask, ColoredGraph.empty, packColorBits_false]

private lemma rep2_split (p : ℕ) :
    Assn.list p (List.replicate 2 0) = (p ↦ 0) * (p + 1 ↦ 0) := by
  simp [Assn.list]

private lemma repWitCtx_split (p n dLen : ℕ) :
    Assn.list p (List.replicate (8 + n + dLen) 0) =
      (p ↦ 0) * (p + 1 ↦ 0) * (p + 2 ↦ 0) * (p + 3 ↦ 0) *
      (p + 4 ↦ 0) * (p + 5 ↦ 0) * (p + 6 ↦ 0) * (p + 7 ↦ 0) *
      Assn.list (p + 8) (List.replicate n 0) *
      Assn.list (p + 8 + n) (List.replicate dLen 0) := by
  have h1 : List.replicate (8 + n + dLen) 0 =
      List.replicate 8 0 ++ (List.replicate n 0 ++ List.replicate dLen 0) := by
    rw [← List.replicate_add, ← List.replicate_add, Nat.add_assoc]
  rw [h1, Assn.list_append, Assn.list_append]
  simp only [List.length_replicate]
  simp [Assn.list, mul_assoc, Nat.add_assoc]

private lemma witCtx_join {numColors : ℕ} (p ell n : ℕ)
    (A : Mso.DTA (Fin (treeAlphabetSize ell (2 ^ numColors) 1) × (Fin 1 → Bool))) :
    (p ↦ ell) * (p + 1 ↦ n) * (p + 2 ↦ numColors) * (p + 3 ↦ A.numStates) *
      (p + 4 ↦ A.init.1) * (p + 5 ↦ (ell + 1) ^ (ell + 1)) *
      (p + 6 ↦ 3 ^ (ell + 1)) * (p + 7 ↦ 2 ^ numColors) *
      Assn.list (p + 8) (List.replicate n 0) *
      Assn.list (p + 8 + n) (encodeWitDelta A) =
    Assn.list p (witCtxList ell n numColors (ColoredGraph.empty numColors n).colorMask A) := by
  unfold witCtxList localColCount
  rw [emptyColorMask_map_eq, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Nat.zero_add]
  simp [Assn.list, mul_assoc, Nat.add_assoc]

private structure InitCtxsWs (ws b pDeltaSrc numColors k n Q pCol p3B σ : ℕ) (h : DynHdr) : Prop where
  hb : b + 36 ≤ 2 ^ ws
  hpCl : h.pClCtx + 2 ≤ 2 ^ ws
  hpWit8 : h.pWitCtx + 8 < 2 ^ ws
  hpWit : h.pWitCtx + (8 + n + σ * 2 * Q * Q) + 16 < 2 ^ ws
  hpDel : pDeltaSrc + σ * 2 * Q * Q ≤ 2 ^ ws
  hpCol_call : dynBagCap k ^ dynBagCap k + dynBagCap k + 16 < 2 ^ ws
  hp3B_call : 3 ^ dynBagCap k + dynBagCap k + 16 < 2 ^ ws
  hp2C_call : 2 ^ numColors + numColors + 16 < 2 ^ ws
  hell : dynEllAut k < 2 ^ ws
  hB : dynBagCap k < 2 ^ ws
  hn : n < 2 ^ ws
  hnumC : numColors < 2 ^ ws
  hQ : Q < 2 ^ ws
  hcCl : h.cCl < 2 ^ ws
  hpCol : pCol < 2 ^ ws
  hp3B : p3B < 2 ^ ws
  hp2C : 2 ^ numColors < 2 ^ ws
  hsig : σ < 2 ^ ws
  hsig2 : σ * 2 < 2 ^ ws
  hsig2Q : σ * 2 * Q < 2 ^ ws
  hdLen : σ * 2 * Q * Q < 2 ^ ws
  hB_p2C : dynBagCap k * 2 ^ numColors < 2 ^ ws
  hB_B : dynBagCap k * dynBagCap k < 2 ^ ws
  hp3B_1 : p3B + 1 < 2 ^ ws
  hp3B_1_Bp2C : p3B + 1 + dynBagCap k * 2 ^ numColors < 2 ^ ws

private lemma initCtxsWs_of_pre {ws b pDeltaSrc numColors M k n : ℕ}
    (A : Mso.DTA (Fin (treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1) × (Fin 1 → Bool)))
    {h : DynHdr}
    (hpm : h.ParamsMatch M k numColors A.numStates n)
    (hws : h.pWitCtx + (8 + n + treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      A.numStates * A.numStates) + h.Swit + 2 ^ numColors + 3 ^ h.B +
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 * A.numStates * A.numStates + 64 < 2 ^ ws)
    (hb : b + 36 ≤ 2 ^ ws)
    (hpCl : h.pClCtx + 2 ≤ 2 ^ ws)
    (hpDel : pDeltaSrc + treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 * 2 *
      A.numStates * A.numStates ≤ 2 ^ ws)
    (hcCl : h.cCl < 2 ^ ws)
    (hQ_lt : h.Q < 2 ^ ws) :
    let ell := dynEllAut k
    let B := dynBagCap k
    let Q := A.numStates
    let σ := treeAlphabetSize ell (2 ^ numColors) 1
    InitCtxsWs ws b pDeltaSrc numColors k n Q (B ^ B) (3 ^ B) σ h := by
  dsimp only
  have hQ_pos : 1 ≤ A.numStates := A.init.pos
  have hB_eq_ell : dynBagCap k = dynEllAut k + 1 := rfl
  have hB_ge2 : 2 ≤ dynBagCap k := by unfold dynBagCap dynEllAut leanDynWidth; wr_omega
  have hB_pos : 1 ≤ dynBagCap k := by wr_omega
  obtain ⟨-, -, -, -, hB_eq, -, -, -, -, -, -, hSwit_eq, hQ_eq, -⟩ := hpm
  have hpCol_le : dynBagCap k ^ dynBagCap k ≤ h.Swit := by
    rw [hSwit_eq, hB_eq_ell]; unfold dynSwit localColCount
    exact Nat.le_mul_of_pos_right _ (by wr_omega)
  have hB_lt_pCol : dynBagCap k < dynBagCap k ^ dynBagCap k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hB_ge2 (dynBagCap k))
  have hB_lt_p3B : dynBagCap k < 3 ^ dynBagCap k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) (dynBagCap k))
  have hnumC_lt_p2C : numColors < 2 ^ numColors := Nat.lt_two_pow_self
  have hsig_eq : 3 ^ dynBagCap k + 1 + dynBagCap k * 2 ^ numColors + dynBagCap k * dynBagCap k =
      treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 := by
    unfold treeAlphabetSize; rw [← hB_eq_ell]; ring
  have hp2C_le_sig : 2 ^ numColors ≤ treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1 := by
    have h1 : 2 ^ numColors ≤ dynBagCap k * 2 ^ numColors := Nat.le_mul_of_pos_left _ hB_pos
    wr_omega
  wr_set Q := A.numStates
  wr_set σ := treeAlphabetSize (dynEllAut k) (2 ^ numColors) 1
  have hsig_le : σ ≤ σ * 2 * Q * Q := by
    have h1 : 1 ≤ 2 * Q * Q := by
      rw [Nat.mul_assoc]; exact Nat.mul_pos (by decide) (Nat.mul_pos hQ_pos hQ_pos)
    calc σ = σ * 1 := (Nat.mul_one _).symm
      _ ≤ σ * (2 * Q * Q) := Nat.mul_le_mul_left _ h1
      _ = σ * 2 * Q * Q := by ring
  have hsig2_le : σ * 2 ≤ σ * 2 * Q * Q := by
    have h1 : 1 ≤ Q * Q := Nat.mul_pos hQ_pos hQ_pos
    calc σ * 2 = σ * 2 * 1 := (Nat.mul_one _).symm
      _ ≤ σ * 2 * (Q * Q) := Nat.mul_le_mul_left _ h1
      _ = σ * 2 * Q * Q := by ring
  have hsig2Q_le : σ * 2 * Q ≤ σ * 2 * Q * Q := Nat.le_mul_of_pos_right _ hQ_pos
  rw [hB_eq] at hws
  refine ⟨hb, hpCl, by wr_omega, by wr_omega, hpDel, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by rw [← hQ_eq]; exact hQ_lt, hcCl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

set_option maxHeartbeats 400000 in
theorem dynInitCtxs_meets {ws : ℕ} {prog : Program} {f powP copyP : ℕ} {Kpow : ℕ}
    (hp : prog.procs[f]? = some (dynInitCtxs powP copyP))
    (hpow : Meets ws prog powP ((dtaPowSpec ws).withCost fun (_, e) _ => Kpow * (e + 1)))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets ws prog f ((dynInitCtxsSpec ws).withCost fun d _ =>
      let ell := dynEllAut d.k
      let B := dynBagCap d.k
      let Q := (witnessDTA ell d.numColors d.φ).numStates
      let σ := treeAlphabetSize ell (2 ^ d.numColors) 1
      Kpow * (2 * B + d.numColors + 3) + 17 * (σ * 2 * Q * Q) + 250) := by
  sep_enter d with hpm hws
  sep_words
  rcases d with ⟨numColors, M, k, n, φ, h⟩
  dsimp only at *
  revert hpm hws hwords_3 hwords_3_1 hwords_4 hwords_4_1 hwords_6
  generalize witnessDTA (dynEllAut k) numColors φ = A
  intro hpm hws hwords_3 hwords_3_1 hwords_4 hwords_4_1 hwords_6
  let ell := dynEllAut k
  let B := dynBagCap k
  let Q := A.numStates
  let σ := treeAlphabetSize ell (2 ^ numColors) 1
  have hB_eq_ell : B = ell + 1 := rfl
  have hto_len : h.toList.length = 36 := DynHdr.toList_length h
  have hdel_len : (encodeWitDelta A).length = σ * 2 * Q * Q := encodeWitDelta_length A
  have hb_ws : b + 36 ≤ 2 ^ ws := by
    have hne : h.toList ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have := hwords hne; rw [hto_len] at this; exact this
  have hpCl_ws : h.pClCtx + 2 ≤ 2 ^ ws := by simpa using hwords_2
  have hσ_pos : 1 ≤ σ := by
    have h1 : 1 ≤ 3 ^ (ell + 1) := Nat.one_le_pow _ _ (by decide)
    unfold σ treeAlphabetSize; wr_omega
  have hQ_pos : 1 ≤ Q := A.init.pos
  have hpDel_ws : pDeltaSrc + σ * 2 * Q * Q ≤ 2 ^ ws := by
    have hpos : 0 < σ * 2 * Q * Q := by
      have := Nat.mul_pos hσ_pos (by decide : 0 < 2)
      have := Nat.mul_pos this hQ_pos
      exact Nat.mul_pos this hQ_pos
    have hne : encodeWitDelta A ≠ [] := List.ne_nil_of_length_pos (by rw [hdel_len]; exact hpos)
    have := hwords_4 hne; rw [hdel_len] at this; exact this
  have hcCl_lt : h.cCl < 2 ^ ws := hwords_1 _ (by simp [DynHdr.toList])
  have hQ_lt : h.Q < 2 ^ ws := hwords_1 _ (by simp [DynHdr.toList])
  have hW : InitCtxsWs ws b pDeltaSrc numColors k n Q (B ^ B) (3 ^ B) σ h :=
    initCtxsWs_of_pre A hpm hws hb_ws hpCl_ws hpDel_ws hcCl_lt hQ_lt
  obtain ⟨hn_eq, -, hnumC_eq, hell_eq, hB_eq, -, -, -, -, -, -, -, hQ_eq, -⟩ := hpm
  wr_set pCol := B ^ B with hpCol_def
  wr_set p3B := 3 ^ B with hp3B_def
  have hpCol : B ^ B = pCol := rfl
  have hp3B : 3 ^ B = p3B := rfl
  have hsig_eq : p3B + 1 + dynBagCap k * 2 ^ numColors + dynBagCap k * dynBagCap k = σ := by
    rw [← hp3B]; unfold σ treeAlphabetSize; rw [← hB_eq_ell]; ring
  clear hws hb_ws hpCl_ws hpDel_ws hcCl_lt hQ_lt hσ_pos hQ_pos
    hwords hwords_1 hwords_2 hwords_2_1 hwords_3 hwords_3_1 hwords_4 hwords_4_1 hpCol_def hp3B_def
  clear_value pCol p3B
  sep_apply (rep2_split h.pClCtx)
  sep_apply (repWitCtx_split h.pWitCtx n (σ * 2 * Q * Q))
  -- Phase 1: 8 header reads
  have hb := hW.hb
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ,
    hn_eq, hnumC_eq, hell_eq, hB_eq, hQ_eq] at hvN hvNumC hvEll hvB hvCCl hvQ hvPClCtx hvPWitCtx
  subst vN vNumC vEll vB vCCl vQ vPClCtx vPWitCtx
  clear hb hto_len hn_eq hnumC_eq hB_eq hQ_eq
  -- Phase 2: 2 closure context stores
  have hpCl := hW.hpCl; have hcCl_lt := hW.hcCl; have hell_lt := hW.hell
  sep_step -- mem[vPClCtx] := vCCl
  sep_step -- mem[vPClCtx + 1] := vEll
  clear hpCl hcCl_lt
  -- Phase 3: 3 power calls + vSig + vDLen
  have hpCol_ws := hW.hpCol_call
  sep_step from (B, B) -- vPCol
  rw [hpCol]; clear hpCol_ws
  have hp3B_ws := hW.hp3B_call
  sep_step from (3, B) -- vP3B
  rw [hp3B]; clear hp3B_ws
  have hp2C_ws := hW.hp2C_call
  sep_step from (2, numColors) -- vP2C
  clear hp2C_ws
  have hp3B_1_lt := hW.hp3B_1; have hB_p2C_lt := hW.hB_p2C
  have hp3B_1_Bp2C_lt := hW.hp3B_1_Bp2C; have hB_B_lt := hW.hB_B
  have hsig_lt := hW.hsig
  sep_step -- vSig
  rw [hsig_eq] at hvSig; subst vSig
  clear hp3B_1_lt hB_p2C_lt hp3B_1_Bp2C_lt hB_B_lt hsig_lt hsig_eq
  have hsig2_lt := hW.hsig2; have hsig2Q_lt := hW.hsig2Q; have hdLen_lt := hW.hdLen
  sep_step -- vDLen
  subst vDLen
  clear hsig2_lt hsig2Q_lt hdLen_lt
  -- Phase 4: 8 witness context header stores
  have hpWit8 := hW.hpWit8; have hn_lt := hW.hn; have hnumC_lt := hW.hnumC
  have hQ_lt := hW.hQ; have hpCol_lt := hW.hpCol; have hp3B_lt := hW.hp3B; have hp2C_lt := hW.hp2C
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  clear hpWit8 hell_lt hn_lt hnumC_lt hQ_lt hpCol_lt hp3B_lt hp2C_lt
  -- Phase 5: copy transition table and rejoin
  have hpWit := hW.hpWit; have hpDel := hW.hpDel
  clear hW
  have hdel_len' : σ * 2 * A.numStates * A.numStates = (encodeWitDelta A).length := hdel_len.symm
  have hcopy_len : (List.replicate (σ * 2 * Q * Q) 0).length = (encodeWitDelta A).length := by
    rw [List.length_replicate, hdel_len]
  sep_step from (encodeWitDelta A, List.replicate (σ * 2 * Q * Q) 0)
  sep_apply (show (h.pClCtx ↦ h.cCl) * (h.pClCtx + 1 ↦ ell) =
      Assn.list h.pClCtx [h.cCl, h.ell_aut] by rw [hell_eq]; simp [Assn.list]; rfl)
  sep_apply (show (h.pWitCtx ↦ ell) * (h.pWitCtx + 1 ↦ n) * (h.pWitCtx + 2 ↦ numColors) *
      (h.pWitCtx + 3 ↦ Q) * (h.pWitCtx + 4 ↦ A.init.1) * (h.pWitCtx + 5 ↦ pCol) *
      (h.pWitCtx + 6 ↦ p3B) * (h.pWitCtx + 7 ↦ 2 ^ numColors) *
      Assn.list (h.pWitCtx + 8) (List.replicate n 0) *
      Assn.list (h.pWitCtx + 8 + n) (encodeWitDelta A) =
      Assn.list h.pWitCtx (witCtxList ell n numColors (ColoredGraph.empty numColors n).colorMask A) by
    rw [← hpCol, ← hp3B, hB_eq_ell]; exact witCtx_join h.pWitCtx ell n A)
  sep_step
  rw [hdel_len]
  push_cast; wr_linarith only []

end InitCtxs

/-! ## Section 2: Empty Tree/Stats/Free-Stack Initializer (`dynInitEmptyArrays`) -/

section InitEmptyArrays

/-- Populates the empty binary heap tree (`pPar..pTop`), fills retired parent entries with `cap`,
computes initial tree stats (`pHeight..pCmp`), and initializes `pFree`. -/
wram_def dynInitEmptyArrays (fillP initTreeP initStatsP initFreeP : ℕ) (b) {
  vN := mem[b]
  vB := mem[b + 4]
  vCap := mem[b + 6]
  vM0 := mem[b + 7]
  vPPar := mem[b + 15]
  vPLeft := mem[b + 16]
  vPRight := mem[b + 17]
  vPBagLen := mem[b + 18]
  vPBag := mem[b + 19]
  vPDep := mem[b + 21]
  vPHeight := mem[b + 22]
  vPSize := mem[b + 23]
  vPCmp := mem[b + 24]
  vPTop := mem[b + 25]
  vPFree := mem[b + 31]
  vTmp := initTreeP(vPPar, vPLeft, vPRight, vPBagLen, vPBag, vPDep, vPTop, vN, vCap, vB)
  vTmp := fillP(vPPar + vM0, vCap - vM0, vCap)
  vTmp := initStatsP(vPLeft, vPRight, vPBagLen, vPHeight, vPSize, vPCmp, vM0, vCap)
  vTmp := initFreeP(vPFree, vM0, vCap)
  return 0
}

/-- Input bundle for `dynInitEmptyArrays`. -/
structure DynInitEmptyArrIn where
  M : ℕ
  k : ℕ
  numColors : ℕ
  Q : ℕ
  n : ℕ
  h : DynHdr

def dynInitEmptyArraysSpec (ws : ℕ) : Spec DynInitEmptyArrIn where
  pre := fun d args =>
    ⨆ b : ℕ,
      let cap := d.h.cap
      let B := d.h.B
      ⌜args = [b] ∧
        1 ≤ d.M ∧ d.h.ParamsMatch d.M d.k d.numColors d.Q d.n ∧
        d.h.mLive = max d.n 1 ∧
        2 * cap + cap * B + d.h.pFree + cap + 64 < 2 ^ ws⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pPar (List.replicate cap 0) *
      Assn.list d.h.pLeft (List.replicate cap 0) *
      Assn.list d.h.pRight (List.replicate cap 0) *
      Assn.list d.h.pBagLen (List.replicate cap 0) *
      Assn.list d.h.pBag (List.replicate (cap * B) 0) *
      Assn.list d.h.pDep (List.replicate cap 0) *
      Assn.list d.h.pHeight (List.replicate cap 0) *
      Assn.list d.h.pSize (List.replicate cap 0) *
      Assn.list d.h.pCmp (List.replicate cap 0) *
      Assn.list d.h.pTop (List.replicate d.n 0) *
      Assn.list d.h.pFree (List.replicate cap 0)
  post := fun d args o =>
    ⨆ b : ℕ,
      let cap := d.h.cap
      let B := d.h.B
      let m := max d.n 1
      ⌜args = [b] ∧ o = 0⌝ *
      Assn.list b d.h.toList *
      Assn.list d.h.pPar (initParListFull cap d.n) *
      Assn.list d.h.pLeft (initLeftList cap d.n) *
      Assn.list d.h.pRight (initRightList cap d.n) *
      Assn.list d.h.pBagLen (initBLList cap d.n) *
      Assn.list d.h.pBag (initBagFlat cap B d.n) *
      Assn.list d.h.pDep (initDepList cap d.n) *
      Assn.list d.h.pHeight (initStepHeight cap m 0) *
      Assn.list d.h.pSize (initStepSize cap m 0) *
      Assn.list d.h.pCmp (initStepCmp cap d.n m 0) *
      Assn.list d.h.pTop (List.range d.n) *
      Assn.list d.h.pFree (initFreeList cap d.n)

set_option maxHeartbeats 1200000 in
theorem dynInitEmptyArrays_meets {ws : ℕ} {prog : Program}
    {f fillP initTreeP initStatsP initFreeP : ℕ} {Ktree Kstats : ℕ}
    (hp : prog.procs[f]? = some (dynInitEmptyArrays fillP initTreeP initStatsP initFreeP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => 14 * x.1.length + 10))
    (htree : Meets ws prog initTreeP ((tdInitEmptyTreeSpec ws).withCost fun (n, cap, B) _ =>
      Ktree * (cap * B + n + 1)))
    (hstats : Meets ws prog initStatsP ((tdInitEmptyStatsSpec ws).withCost fun (_, cap) _ =>
      Kstats * (cap + 1)))
    (hfree : Meets ws prog initFreeP ((dynInitFreeStackSpec ws).withCost fun (cap, _) _ =>
      40 * cap + 30)) :
    Meets ws prog f ((dynInitEmptyArraysSpec ws).withCost fun d _ =>
      Ktree * (d.h.cap * d.h.B + d.n + 1) + Kstats * (d.h.cap + 1) + 54 * d.h.cap + 250) := by
  sep_enter d with hM hpm hmLive hws
  sep_words
  rcases d with ⟨M, k, numColors, Q, n, h⟩
  dsimp only at hM hpm hmLive hws hwords hwords_2 ⊢
  obtain ⟨hn_eq, -, -, -, hB_eq, -, hcap_eq, -, -, -, -, -, -, -⟩ := hpm
  have hB_pos : 1 ≤ h.B := by rw [hB_eq]; unfold dynBagCap; wr_omega
  have hm_lt_cap : max n 1 < h.cap := by
    have h1 := emptyHeapAT_m_lt_shrinkT hM k n
    have h2 := dynShrinkThreshLin_le_dynCap M k n
    rw [hcap_eq]; wr_omega
  have hm_cap : max n 1 ≤ h.cap := le_of_lt hm_lt_cap
  have hto_len : h.toList.length = 36 := DynHdr.toList_length h
  have hb_ws : b + 36 ≤ 2 ^ ws := by
    have h1 := hwords (by intro h0; have := congrArg List.length h0; simp [hto_len] at this)
    simpa [hto_len] using h1
  have hpPar_ws : h.pPar + h.cap ≤ 2 ^ ws := by
    have h1 := hwords_2 (by intro h0; have := congrArg List.length h0; simp at this; wr_omega)
    simpa using h1
  clear hB_eq hcap_eq hwords hwords_1 hwords_2 hwords_2_1 hwords_3 hwords_3_1 hwords_4 hwords_4_1
    hwords_5 hwords_5_1 hwords_6 hwords_6_1 hwords_7 hwords_7_1 hwords_8 hwords_8_1
    hwords_9 hwords_9_1 hwords_10 hwords_10_1 hwords_11 hwords_11_1 hwords_12 hwords_12_1
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [DynHdr.toList, List.getElem_cons_zero, List.getElem_cons_succ, hn_eq, hmLive] at hvN hvB hvCap hvM0 hvPPar hvPLeft hvPRight hvPBagLen hvPBag hvPDep hvPHeight hvPSize hvPCmp hvPTop hvPFree
  subst vN vB vCap vM0 vPPar vPLeft vPRight vPBagLen vPBag vPDep vPHeight vPSize vPCmp vPTop vPFree
  sep_step from (n, h.cap, h.B)
  have hpar_split : Assn.list h.pPar (initParList h.cap n) =
      Assn.list h.pPar ((initParList h.cap n).take (max n 1)) *
      Assn.list (h.pPar + max n 1) ((initParList h.cap n).drop (max n 1)) := by
    have htl : ((initParList h.cap n).take (max n 1)).length = max n 1 := by
      rw [List.length_take, initParList_len]; exact Nat.min_eq_left hm_cap
    have h1 := Assn.list_append h.pPar ((initParList h.cap n).take (max n 1))
      ((initParList h.cap n).drop (max n 1))
    rw [List.take_append_drop, htl] at h1
    exact h1
  have hdrop_len : ((initParList h.cap n).drop (max n 1)).length = h.cap - max n 1 := by
    rw [List.length_drop, initParList_len]
  sep_apply hpar_split
  sep_step from ((initParList h.cap n).drop (max n 1), h.cap)
  sep_apply (show Assn.list h.pPar ((initParList h.cap n).take (max n 1)) *
      Assn.list (h.pPar + max n 1) (List.replicate ((initParList h.cap n).drop (max n 1)).length h.cap) =
      Assn.list h.pPar (initParListFull h.cap n) by
    rw [hdrop_len, ← initParList_set_tail_eq h.cap n hm_cap, Assn.list_append]
    have htl : ((initParList h.cap n).take (max n 1)).length = max n 1 := by
      rw [List.length_take, initParList_len]; exact Nat.min_eq_left hm_cap
    rw [htl])
  sep_step from (n, h.cap)
  sep_step from (h.cap, n)
  sep_step

end InitEmptyArrays


end MinorDecomp.Dyn
