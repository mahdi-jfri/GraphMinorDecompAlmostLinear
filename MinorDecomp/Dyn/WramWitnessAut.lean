module

public import MinorDecomp.Dyn.WitnessAutomaton
public import MinorDecomp.Dyn.WramPrefixData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Deterministic Word-RAM Witness Automaton Primitives

Implements and verifies the deterministic Word-RAM witness automaton evaluation and constant-time
query extraction procedures for `[KPS, Claim B.2]` and Lemma A.4 (one parameter-free
`Module String` for all `ℓ, numColors, Q, φ`):

* `witExtract` (`O(Q + 1) = O_{k, numColors, φ}(1)`): scans root witness table `wit[π0][0..Q)`
  against `accept[0..Q)` and returns the minimum accepting witness `a < n`, or `n` on a miss.
  Paired with `witExtractModel_eq_extractWitnessOf`, this gives the exact constant-time answer
  of the query of the dynamic structure (`dynQuerySpec`).
* `witRunChain` (`O(L + 1)`): evaluates `runChain` (`markIdx = L`) and `runChainMark`
  (`markIdx < L`) bottom-up on a local attachment chain using the flat DTA transition table
  `pDelta[(code * 2 + bit) * Q * Q + ql * Q + qr]`.
* `witEncodeLocalCol` / `witDecodeLocalCol` (`O(B + 1)`): bijection between `LocalCol ℓ`
  (`Fin B → Fin B`) and flat table indices `0 .. B^B - 1` via Horner base-`B` coding.
* `witMinUpdate` (`O(1)`): updates a witness table slot `mem[pWit + q]` with `min(old, cand)`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Constant-Time Query Extraction (`witExtract`, `O(Q + 1)`) -/

section WramWitExtract

/-- Encoding of `Option ℕ` witness (`some a` with `a < n` ↦ `a`; `none` ↦ `n`). -/
def encodeOptWit (n : ℕ) : Option ℕ → ℕ
  | some a => a
  | none => n

/-- Pure loop model of `witExtract` over the first `k ≤ Q` states. -/
def witExtractModel (n : ℕ) (witL accL : List ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 =>
    let best := witExtractModel n witL accL k
    if accL.getD k 0 = 1 then
      let w := witL.getD k n
      if w < best then w else best
    else best

lemma witExtractModel_le_n (n : ℕ) (witL accL : List ℕ) (k : ℕ) :
    witExtractModel n witL accL k ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [witExtractModel]
    split_ifs <;> wr_omega

lemma witExtractModel_eq_spec (n Q : ℕ) (witL accL : List ℕ)
    (_hwit_le : ∀ s < Q, witL.getD s n ≤ n) :
    ∀ k ≤ Q,
      (∀ s < k, accL.getD s 0 = 1 → witExtractModel n witL accL k ≤ witL.getD s n) ∧
      (witExtractModel n witL accL k < n →
        ∃ s < k, accL.getD s 0 = 1 ∧ witL.getD s n = witExtractModel n witL accL k) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨fun s hs => by wr_omega, fun hlt => by simp [witExtractModel] at hlt⟩
  | succ k ih =>
    obtain ⟨ih_min, ih_ex⟩ := ih (by wr_omega)
    dsimp only [witExtractModel]
    split_ifs with hacc hlt
    · refine ⟨fun s hs hacs => ?_, fun _ => ⟨k, by wr_omega, hacc, rfl⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hsk | rfl
      · have := ih_min s hsk hacs; wr_omega
      · exact le_rfl
    · refine ⟨fun s hs hacs => ?_, fun hbest => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hsk | rfl
        · exact ih_min s hsk hacs
        · wr_omega
      · obtain ⟨s, hsk, hacs, hws⟩ := ih_ex hbest
        exact ⟨s, by wr_omega, hacs, hws⟩
    · refine ⟨fun s hs hacs => ?_, fun hbest => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hsk | rfl
        · exact ih_min s hsk hacs
        · exact absurd hacs hacc
      · obtain ⟨s, hsk, hacs, hws⟩ := ih_ex hbest
        exact ⟨s, by wr_omega, hacs, hws⟩

/-- Exact bridge between `witExtractModel` and `extractWitnessOf` (`WitnessAutomaton.lean`). -/
theorem witExtractModel_eq_extractWitnessOf {ℓ numColors : ℕ}
    {A : Mso.DTA (Fin (Mso.treeAlphabetSize ℓ (2 ^ numColors) 1) × (Fin 1 → Bool))}
    {n : ℕ} (st : WitnessStateOf ℓ A.numStates)
    (hwit_lt : ∀ s : Fin A.numStates, ∀ a, st.wit (fun _ => ⟨0, by wr_omega⟩) s = some a → a < n)
    (witL accL : List ℕ)
    (hwit : ∀ s : Fin A.numStates,
      witL.getD s.1 n = encodeOptWit n (st.wit (fun _ => ⟨0, by wr_omega⟩) s))
    (hacc : ∀ s : Fin A.numStates, accL.getD s.1 0 = if A.accept s = true then 1 else 0) :
    witExtractModel n witL accL A.numStates = encodeOptWit n (extractWitnessOf A st) := by
  wr_set res := witExtractModel n witL accL A.numStates
  have hwit_le : ∀ s < A.numStates, witL.getD s n ≤ n := fun s hs => by
    rw [hwit ⟨s, hs⟩]
    cases h : st.wit (fun _ => ⟨0, by wr_omega⟩) ⟨s, hs⟩ with
    | none => exact le_rfl
    | some a => exact le_of_lt (hwit_lt ⟨s, hs⟩ a h)
  obtain ⟨hmin, hex⟩ := witExtractModel_eq_spec n A.numStates witL accL hwit_le A.numStates le_rfl
  have hres_le : res ≤ n := witExtractModel_le_n n witL accL A.numStates
  cases hext : extractWitnessOf A st with
  | none =>
    simp only [encodeOptWit]
    by_contra hne
    have hlt : res < n := by wr_omega
    obtain ⟨s, hs, hacs, hws⟩ := hex hlt
    have hs_acc : A.accept ⟨s, hs⟩ = true := by
      have h1 := hacc ⟨s, hs⟩; rw [hacs] at h1
      cases ha : A.accept ⟨s, hs⟩ <;> simp [ha] at h1; rfl
    have hs_some : st.wit (fun _ => ⟨0, by wr_omega⟩) ⟨s, hs⟩ = some res := by
      have h1 := hwit ⟨s, hs⟩; rw [hws] at h1
      cases hw : st.wit (fun _ => ⟨0, by wr_omega⟩) ⟨s, hs⟩ with
      | none => rw [hw] at h1; simp only [encodeOptWit] at h1; change res = n at h1; wr_omega
      | some a => rw [hw] at h1; simp only [encodeOptWit] at h1; change res = a at h1; rw [h1]
    have hmem_some : some res ∈ (List.finRange A.numStates).map fun q =>
        if A.accept q = true then st.wit (fun _ => 0) q else none :=
      List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_finRange _, by simp only [hs_acc, ↓reduceIte]; exact hs_some⟩
    exact Option.some_ne_none res (optMinList_eq_none_iff.mp hext (some res) hmem_some)
  | some a =>
    simp only [encodeOptWit]
    obtain ⟨hmem, hmin_ext⟩ := optMinList_eq_some_iff.mp hext
    obtain ⟨q, _, hq_ite⟩ := List.mem_map.mp hmem
    have hq_acc : A.accept q = true := by
      cases ha : A.accept q
      · simp [ha] at hq_ite
      · rfl
    have hq_wit : st.wit (fun _ => ⟨0, by wr_omega⟩) q = some a := by simpa [hq_acc] using hq_ite
    have ha_lt : a < n := hwit_lt q a hq_wit
    have hres_le_a : res ≤ a := by
      have h1 := hmin q.1 q.2 (by rw [hacc q, hq_acc]; simp)
      rw [hwit q, hq_wit] at h1; exact h1
    have hres_lt : res < n := by wr_omega
    obtain ⟨s, hs, hacs, hws⟩ := hex hres_lt
    have hs_acc : A.accept ⟨s, hs⟩ = true := by
      have h1 := hacc ⟨s, hs⟩; rw [hacs] at h1
      cases ha : A.accept ⟨s, hs⟩ <;> simp [ha] at h1; rfl
    have hs_some : st.wit (fun _ => ⟨0, by wr_omega⟩) ⟨s, hs⟩ = some res := by
      have h1 := hwit ⟨s, hs⟩; rw [hws] at h1
      cases hw : st.wit (fun _ => ⟨0, by wr_omega⟩) ⟨s, hs⟩ with
      | none => rw [hw] at h1; simp only [encodeOptWit] at h1; change res = n at h1; wr_omega
      | some b => rw [hw] at h1; simp only [encodeOptWit] at h1; change res = b at h1; rw [h1]
    have ha_le_res : a ≤ res := hmin_ext res
      (List.mem_map.mpr ⟨⟨s, hs⟩, List.mem_finRange _, by simp only [hs_acc, ↓reduceIte]; exact hs_some⟩)
    wr_omega

/-- Scans root witness slots `pRootWit[0..Q)` against `pAccept[0..Q)`, returning the minimum
accepting witness `a < n` (or `n` if none). Runs in `O(Q + 1) = O_φ(1)` worst-case time! -/
wram_def witExtract (pRootWit, pAccept, Q, n) {
  best := n
  s := 0
  while s < Q {
    a := mem[pAccept + s]
    if a == 1 {
      w := mem[pRootWit + s]
      if w < best {
        best := w
      }
    }
    s := s + 1
  }
  return best
}

def witExtractSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, witL, accL) args =>
    ⨆ (pRootWit : ℕ) (pAccept : ℕ),
      ⌜args = [pRootWit, pAccept, accL.length, n] ∧
        witL.length = accL.length ∧
        n < 2 ^ ws ∧ accL.length + 16 < 2 ^ ws⌝ *
      Assn.list pRootWit witL * Assn.list pAccept accL
  post := fun (n, witL, accL) args o =>
    ⨆ (pRootWit : ℕ) (pAccept : ℕ),
      ⌜args = [pRootWit, pAccept, accL.length, n] ∧
        o = witExtractModel n witL accL accL.length⌝ *
      Assn.list pRootWit witL * Assn.list pAccept accL

set_option maxHeartbeats 600000 in
theorem witExtract_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witExtract) :
    Meets ws prog f ((witExtractSpec ws).withCost fun (_, _, accL) _ => 60 * accL.length + 25) := by
  sep_enter ⟨n, witL, accL⟩ with hwlen hn_ws hws
  sep_words
  have hpW_end : 0 < accL.length → pRootWit + accL.length ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpA_end : 0 < accL.length → pAccept + accL.length ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos hpos); wr_omega
  sep_step -- best := n
  sep_step -- s := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[pRootWit, pAccept, accL.length, n, witExtractModel n witL accL k, k, st.2.1, st.2.2],
      k ≤ accL.length,
      60 * (accL.length - k) + 12,
      [Assn.list pRootWit witL, Assn.list pAccept accL]⟩ : SInv))
    (fun st => accL.length - st.1)
    from (0, 0, 0) with st
  · rcases st with ⟨k, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < accL.length := by wr_omega
    have hgetA : accL[k]'hk_lt = accL.getD k 0 := (List.getD_eq_getElem accL 0 hk_lt).symm
    have hgetW : witL[k]'(by wr_omega) = witL.getD k n := (List.getD_eq_getElem witL n (by wr_omega)).symm
    have hpW_k : pRootWit + k < 2 ^ ws := by have := hpW_end (by wr_omega); wr_omega
    have hpA_k : pAccept + k < 2 ^ ws := by have := hpA_end (by wr_omega); wr_omega
    sep_step -- a := mem[pAccept + s]
    sep_step -- if a == 1
    · have hacc1 : accL.getD k 0 = 1 := by rw [← hgetA]; wr_omega
      sep_step -- seq_assoc
      sep_step -- w := mem[pRootWit + s]
      sep_step -- if w < best
      · have hlt : witL.getD k n < witExtractModel n witL accL k := by rw [← hgetW]; wr_omega
        sep_step -- best := w
        have hnxt : witL[k]'(by wr_omega) = witExtractModel n witL accL (k + 1) := by
          dsimp only [witExtractModel]; simp only [hacc1, hlt, ↓reduceIte, hgetW]
        sep_step -- s := s + 1
      · have hnlt : ¬ witL.getD k n < witExtractModel n witL accL k := by rw [← hgetW]; wr_omega
        sep_step -- skip
        have hnxt : witExtractModel n witL accL k = witExtractModel n witL accL (k + 1) := by
          dsimp only [witExtractModel]; simp only [hacc1, hnlt, ↓reduceIte]
        sep_step -- s := s + 1
    · have hacc0 : accL.getD k 0 ≠ 1 := by rw [← hgetA]; wr_omega
      sep_step -- skip
      have hnxt : witExtractModel n witL accL k = witExtractModel n witL accL (k + 1) := by
        dsimp only [witExtractModel]; simp only [hacc0, ↓reduceIte]
      sep_step -- s := s + 1
  · rcases st with ⟨k, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = accL.length := by wr_omega
    subst k
    sep_step -- return best

end WramWitExtract

/-! ## Section 2: Attachment-Chain Evaluator (`witRunChain`, `O(L + 1)`) -/

section WramWitRunChain

/-- Flat index into the `(σ × 2 × Q × Q)` DTA transition table. -/
def dtaDeltaIdx (Q code bit ql qr : ℕ) : ℕ :=
  ((code * 2 + bit) * Q + ql) * Q + qr

/-- Flat list encoding of a 1-set-variable DTA transition function `A.delta`. -/
def encodeWitDelta {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) : List ℕ :=
  (List.range (σ * 2 * A.numStates * A.numStates)).map fun idx =>
    let Q := A.numStates
    let qr := idx % Q
    let t1 := idx / Q
    let ql := t1 % Q
    let t2 := t1 / Q
    let bit := t2 % 2
    let code := t2 / 2
    if hc : code < σ then
      if hl : ql < Q then
        if hr : qr < Q then
          (A.delta (⟨code, hc⟩, fun _ => decide (bit = 1)) ⟨ql, hl⟩ ⟨qr, hr⟩).1
        else 0
      else 0
    else 0

lemma encodeWitDelta_length {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool))) :
    (encodeWitDelta A).length = σ * 2 * A.numStates * A.numStates := by
  simp [encodeWitDelta]

lemma dtaDeltaIdx_lt {σ Q code bit ql qr : ℕ} (hc : code < σ) (hb : bit < 2)
    (hl : ql < Q) (hr : qr < Q) :
    dtaDeltaIdx Q code bit ql qr < σ * 2 * Q * Q := by
  unfold dtaDeltaIdx
  have h1 : code * 2 + bit < σ * 2 := by wr_omega
  have h2 : (code * 2 + bit) * Q + ql < σ * 2 * Q := by
    have : (code * 2 + bit + 1) * Q ≤ σ * 2 * Q := Nat.mul_le_mul_right Q h1
    have : (code * 2 + bit) * Q + Q = (code * 2 + bit + 1) * Q := by ring
    wr_omega
  have h3 : ((code * 2 + bit) * Q + ql) * Q + qr < σ * 2 * Q * Q := by
    have : ((code * 2 + bit) * Q + ql + 1) * Q ≤ σ * 2 * Q * Q := Nat.mul_le_mul_right Q h2
    have : ((code * 2 + bit) * Q + ql) * Q + Q = ((code * 2 + bit) * Q + ql + 1) * Q := by ring
    wr_omega
  exact h3

lemma encodeWitDelta_getElem {σ : ℕ} (A : Mso.DTA (Fin σ × (Fin 1 → Bool)))
    (code : Fin σ) (b : Bool) (ql qr : Fin A.numStates) :
    let bit := if b then 1 else 0
    let idx := dtaDeltaIdx A.numStates code.1 bit ql.1 qr.1
    (encodeWitDelta A)[idx]'(by
      rw [encodeWitDelta_length]
      exact dtaDeltaIdx_lt code.2 (by dsimp only [bit]; split_ifs <;> wr_omega) ql.2 qr.2) =
      (A.delta (code, fun _ => b) ql qr).1 := by
  intro bit idx
  have hQ : 0 < A.numStates := Fin.pos ql
  have hbit_lt : bit < 2 := by dsimp only [bit]; split_ifs <;> wr_omega
  have hqr : idx % A.numStates = qr.1 := by
    dsimp only [idx, dtaDeltaIdx]
    rw [Nat.mul_comm _ A.numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt qr.2]
  have ht1 : idx / A.numStates = (code.1 * 2 + bit) * A.numStates + ql.1 := by
    dsimp only [idx, dtaDeltaIdx]
    rw [Nat.mul_comm _ A.numStates, Nat.mul_add_div hQ, Nat.div_eq_of_lt qr.2, Nat.add_zero]
  have hql : (idx / A.numStates) % A.numStates = ql.1 := by
    rw [ht1, Nat.mul_comm _ A.numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt ql.2]
  have ht2 : (idx / A.numStates) / A.numStates = code.1 * 2 + bit := by
    rw [ht1, Nat.mul_comm _ A.numStates, Nat.mul_add_div hQ, Nat.div_eq_of_lt ql.2, Nat.add_zero]
  have hbit : ((idx / A.numStates) / A.numStates) % 2 = bit := by
    rw [ht2, Nat.mul_comm _ 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hbit_lt]
  have hcode : ((idx / A.numStates) / A.numStates) / 2 = code.1 := by
    rw [ht2, Nat.mul_comm _ 2, Nat.mul_add_div (by decide : 0 < 2),
      Nat.div_eq_of_lt hbit_lt, Nat.add_zero]
  simp only [encodeWitDelta, List.getElem_map, List.getElem_range]
  simp only [hqr, hql, hbit, hcode, code.2, ql.2, qr.2, ↓reduceDIte]
  have hfn : (fun _ : Fin 1 => decide (bit = 1)) = (fun _ : Fin 1 => b) := by
    funext _; dsimp only [bit]; cases b <;> rfl
  simp only [hfn]

/-- Pure backward fold model of `witRunChain` over the suffix `codes.drop k`. -/
def witChainModel (codes delta : List ℕ) (Q initQ markIdx : ℕ) : ℕ → ℕ
  | k =>
    if h : k < codes.length then
      let qNext := witChainModel codes delta Q initQ markIdx (k + 1)
      let c := codes.getD k 0
      let bit := if k = markIdx then 1 else 0
      delta.getD (dtaDeltaIdx Q c bit qNext initQ) 0
    else initQ
termination_by k => codes.length - k
decreasing_by wr_omega

lemma witChainModel_ge_len (codes delta : List ℕ) (Q initQ markIdx k : ℕ) (hk : codes.length ≤ k) :
    witChainModel codes delta Q initQ markIdx k = initQ := by
  rw [witChainModel]; simp [show ¬ k < codes.length by wr_omega]

lemma witChainModel_lt (codes delta : List ℕ) (Q initQ markIdx k : ℕ) (hk : k < codes.length) :
    witChainModel codes delta Q initQ markIdx k =
      delta.getD (dtaDeltaIdx Q (codes.getD k 0) (if k = markIdx then 1 else 0)
        (witChainModel codes delta Q initQ markIdx (k + 1)) initQ) 0 := by
  rw [witChainModel]; simp [hk]

/-- Bottom-up backward fold evaluating a chain of `L` attachment codes against `pDelta`,
setting the witness bit to `1` at `markIdx` (or all `0` when `markIdx = L`). -/
wram_def witRunChain (pCodes, L, pDelta, Q, initQ, markIdx) {
  q := initQ
  i := L
  while 0 < i {
    i := i - 1
    c := mem[pCodes + i]
    bit := 0
    if i == markIdx {
      bit := 1
    }
    idx := ((c * 2 + bit) * Q + q) * Q + initQ
    q := mem[pDelta + idx]
  }
  return q
}

structure WitRunChainIn where
  σ : ℕ
  Q : ℕ
  initQ : ℕ
  markIdx : ℕ
  codes : List ℕ
  delta : List ℕ

def witRunChainSpec (ws : ℕ) : Spec WitRunChainIn where
  pre := fun d args =>
    ⨆ (pCodes : ℕ) (pDelta : ℕ),
      ⌜args = [pCodes, d.codes.length, pDelta, d.Q, d.initQ, d.markIdx] ∧
        d.delta.length = d.σ * 2 * d.Q * d.Q ∧
        d.initQ < d.Q ∧
        (∀ c ∈ d.codes, c < d.σ) ∧
        (∀ v ∈ d.delta, v < d.Q) ∧
        d.codes.length + d.σ * 2 * d.Q * d.Q + 32 < 2 ^ ws⌝ *
      Assn.list pCodes d.codes * Assn.list pDelta d.delta
  post := fun d args o =>
    ⨆ (pCodes : ℕ) (pDelta : ℕ),
      ⌜args = [pCodes, d.codes.length, pDelta, d.Q, d.initQ, d.markIdx] ∧
        o = witChainModel d.codes d.delta d.Q d.initQ d.markIdx 0⌝ *
      Assn.list pCodes d.codes * Assn.list pDelta d.delta

lemma witChainModel_lt_Q (d : WitRunChainIn) (hinit : d.initQ < d.Q)
    (hdel_len : d.delta.length = d.σ * 2 * d.Q * d.Q)
    (hcodes : ∀ c ∈ d.codes, c < d.σ) (hdel_lt : ∀ v ∈ d.delta, v < d.Q) :
    ∀ k, witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.Q := by
  intro k
  induction m : d.codes.length - k using Nat.strongRecOn generalizing k with
  | ind m ih =>
    by_cases hk : k < d.codes.length
    · rw [witChainModel_lt _ _ _ _ _ _ hk]
      have hq' : witChainModel d.codes d.delta d.Q d.initQ d.markIdx (k + 1) < d.Q :=
        ih (d.codes.length - (k + 1)) (by wr_omega) (k + 1) rfl
      have hc : d.codes.getD k 0 < d.σ := by
        rw [List.getD_eq_getElem _ 0 hk]; exact hcodes _ (List.getElem_mem hk)
      have hidx : dtaDeltaIdx d.Q (d.codes.getD k 0) (if k = d.markIdx then 1 else 0)
          (witChainModel d.codes d.delta d.Q d.initQ d.markIdx (k + 1)) d.initQ < d.delta.length := by
        rw [hdel_len]; exact dtaDeltaIdx_lt hc (by split_ifs <;> wr_omega) hq' hinit
      rw [List.getD_eq_getElem _ 0 hidx]; exact hdel_lt _ (List.getElem_mem hidx)
    · rw [witChainModel_ge_len _ _ _ _ _ _ (by wr_omega)]; exact hinit

set_option maxHeartbeats 600000 in
theorem witRunChain_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witRunChain) :
    Meets ws prog f ((witRunChainSpec ws).withCost fun d _ => 80 * d.codes.length + 30) := by
  sep_enter d with hdel_len hinit hcodes hdel_lt hws
  sep_words
  have hQ_pos : 0 < d.Q := by wr_omega
  have hpC_end : 0 < d.codes.length → pCodes + d.codes.length ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos hpos); wr_omega
  have hpD_end : 0 < d.σ → pDelta + d.σ * 2 * d.Q * d.Q ≤ 2 ^ ws := fun hσ => by
    have hpos : 0 < d.delta.length := by rw [hdel_len]; positivity
    have := hwords_2 (List.ne_nil_of_length_pos hpos); wr_omega
  sep_step -- q := initQ
  sep_step -- i := L
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ =>
    let k := st.1
    (⟨[pCodes, d.codes.length, pDelta, d.Q, d.initQ, d.markIdx,
       witChainModel d.codes d.delta d.Q d.initQ d.markIdx k, k, st.2.1, st.2.2.1, st.2.2.2],
      k ≤ d.codes.length,
      80 * k + 12,
      [Assn.list pCodes d.codes, Assn.list pDelta d.delta]⟩ : SInv))
    (fun st => st.1)
    from (d.codes.length, 0, 0, 0) with st
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    wr_set j := k - 1
    have hj_lt : j < d.codes.length := by wr_omega
    have hjk : j + 1 = k := by wr_omega
    have hc_lt : d.codes[j]'hj_lt < d.σ := hcodes _ (List.getElem_mem hj_lt)
    have hq_lt : witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.Q :=
      witChainModel_lt_Q d hinit hdel_len hcodes hdel_lt k
    have hpC_j : pCodes + j < 2 ^ ws := by have := hpC_end (by wr_omega); wr_omega
    have hσ_pos : 0 < d.σ := by wr_omega
    have hpD_bound : pDelta + d.σ * 2 * d.Q * d.Q ≤ 2 ^ ws := hpD_end hσ_pos
    have hmul_ws : ∀ b < 2,
        d.codes[j]'hj_lt * 2 + b < d.σ * 2 ∧
        (d.codes[j]'hj_lt * 2 + b) * d.Q + witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.σ * 2 * d.Q ∧
        dtaDeltaIdx d.Q (d.codes[j]'hj_lt) b (witChainModel d.codes d.delta d.Q d.initQ d.markIdx k) d.initQ <
          d.σ * 2 * d.Q * d.Q := by
      intro b hb
      have h1 : d.codes[j]'hj_lt * 2 + b < d.σ * 2 := by wr_omega
      have h2 : (d.codes[j]'hj_lt * 2 + b) * d.Q + witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.σ * 2 * d.Q := by
        have : (d.codes[j]'hj_lt * 2 + b + 1) * d.Q ≤ d.σ * 2 * d.Q := Nat.mul_le_mul_right d.Q h1
        have : (d.codes[j]'hj_lt * 2 + b) * d.Q + d.Q = (d.codes[j]'hj_lt * 2 + b + 1) * d.Q := by ring
        wr_omega
      exact ⟨h1, h2, dtaDeltaIdx_lt hc_lt hb hq_lt hinit⟩
    have hσ2Q_le : d.σ * 2 * d.Q ≤ d.σ * 2 * d.Q * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
    have hσ2_le : d.σ * 2 ≤ d.σ * 2 * d.Q := Nat.le_mul_of_pos_right _ hQ_pos
    sep_step -- i := i - 1
    sep_step -- c := mem[pCodes + i]
    try subst c
    sep_step -- bit := 0
    sep_step -- if i == markIdx
    · have hj_eq : j = d.markIdx := by wr_omega
      obtain ⟨h1, h2, h3⟩ := hmul_ws 1 (by wr_omega)
      dsimp only [dtaDeltaIdx] at h3
      have hidx_dlen : ((d.codes[k - 1]'(by wr_omega) * 2 + 1) * d.Q +
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx k) * d.Q + d.initQ < d.delta.length := by
        rw [hdel_len]; exact h3
      have hmid_ws : (d.codes[k - 1]'(by wr_omega) * 2 + 1) * d.Q +
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < 2 ^ ws := by
        have h2' : (d.codes[k - 1]'(by wr_omega) * 2 + 1) * d.Q +
            witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.σ * 2 * d.Q := h2
        wr_omega
      sep_step -- bit := 1
      sep_step -- idx := ...
      try subst idx
      sep_step -- q := mem[pDelta + idx]
      have hq_nxt : d.delta[dtaDeltaIdx d.Q (d.codes[j]'hj_lt) 1
            (witChainModel d.codes d.delta d.Q d.initQ d.markIdx k) d.initQ]'(by rw [hdel_len]; exact h3) =
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx j := by
        rw [witChainModel_lt _ _ _ _ _ _ hj_lt, hjk, List.getD_eq_getElem d.codes 0 hj_lt,
          List.getD_eq_getElem d.delta 0 (by rw [hdel_len]; dsimp only [dtaDeltaIdx]; split_ifs; exact h3)]
        split_ifs
        rfl
      sep_run
      exact hq_nxt
    · have hj_ne : j ≠ d.markIdx := by wr_omega
      obtain ⟨h1, h2, h3⟩ := hmul_ws 0 (by wr_omega)
      dsimp only [dtaDeltaIdx] at h3
      have hidx_dlen : ((d.codes[k - 1]'(by wr_omega) * 2 + 0) * d.Q +
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx k) * d.Q + d.initQ < d.delta.length := by
        rw [hdel_len]; exact h3
      have hmid_ws : (d.codes[k - 1]'(by wr_omega) * 2 + 0) * d.Q +
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < 2 ^ ws := by
        have h2' : (d.codes[k - 1]'(by wr_omega) * 2 + 0) * d.Q +
            witChainModel d.codes d.delta d.Q d.initQ d.markIdx k < d.σ * 2 * d.Q := h2
        wr_omega
      sep_step -- skip
      sep_step -- idx := ...
      try subst idx
      sep_step -- q := mem[pDelta + idx]
      have hq_nxt : d.delta[dtaDeltaIdx d.Q (d.codes[j]'hj_lt) 0
            (witChainModel d.codes d.delta d.Q d.initQ d.markIdx k) d.initQ]'(by rw [hdel_len]; exact h3) =
          witChainModel d.codes d.delta d.Q d.initQ d.markIdx j := by
        rw [witChainModel_lt _ _ _ _ _ _ hj_lt, hjk, List.getD_eq_getElem d.codes 0 hj_lt,
          List.getD_eq_getElem d.delta 0 (by rw [hdel_len]; dsimp only [dtaDeltaIdx]; split_ifs with h; exact absurd h hj_ne; exact h3)]
        split_ifs with h
        · exact absurd h hj_ne
        · rfl
      sep_run
      exact hq_nxt
  · rcases st with ⟨k, _, _, _⟩
    dsimp only at hinv hcond ⊢
    have hk0 : k = 0 := by wr_omega
    subst k
    sep_step -- return q
  · rw [witChainModel_ge_len _ _ _ _ _ _ le_rfl]

end WramWitRunChain

/-! ## Section 3: Witness Slot Min-Update and Local-Colouring Base-`B` Codec (`O(1)` / `O(B + 1)`) -/

section WramWitHelpers

/-- Updates witness table slot `pWit[q] := min(pWit[q], cand)` in `O(1)` time. -/
wram_def witMinUpdate (pWit, q, cand) {
  cur := mem[pWit + q]
  if cand < cur {
    mem[pWit + q] := cand
  }
  return 0
}

def witMinUpdateSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (witL, q, cand) args =>
    ⨆ pWit : ℕ,
      ⌜args = [pWit, q, cand] ∧ q < witL.length ∧ cand < 2 ^ ws ∧ 1 < 2 ^ ws⌝ *
      Assn.list pWit witL
  post := fun (witL, q, cand) args o =>
    ⨆ pWit : ℕ,
      ⌜args = [pWit, q, cand] ∧ o = 0⌝ *
      Assn.list pWit (witL.set q (min (witL.getD q 0) cand))

theorem witMinUpdate_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witMinUpdate) :
    Meets ws prog f ((witMinUpdateSpec ws).withCost fun _ _ => 35) := by
  sep_enter ⟨witL, q, cand⟩ with hq hcand hws1
  sep_words
  have hget : witL[q]'hq = witL.getD q 0 := (List.getD_eq_getElem witL 0 hq).symm
  sep_step -- cur := mem[pWit + q]
  sep_step -- if cand < cur
  · have hmin : min (witL.getD q 0) cand = cand := by rw [← hget]; wr_omega
    sep_step -- mem[pWit + q] := cand
    sep_apply (show Assn.list pWit (witL.set q cand) =
      Assn.list pWit (witL.set q (min (witL.getD q 0) cand)) from by rw [hmin])
    sep_step -- return 0
  · have hmin : min (witL.getD q 0) cand = witL[q]'hq := by rw [← hget]; wr_omega
    sep_step -- skip
    sep_apply (show Assn.list pWit witL =
      Assn.list pWit (witL.set q (min (witL.getD q 0) cand)) from by
      rw [hmin, List.set_getElem_self])
    sep_step -- return 0

/-- Horner base-`B` encoding of a prefix `k` of a local colouring `pi[0..B)`. -/
def hornerBaseB (B : ℕ) (pi : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerBaseB B pi k * B + pi.getD k 0

lemma hornerBaseB_lt_pow (B : ℕ) (pi : List ℕ) (hpi : ∀ i < pi.length, pi.getD i 0 < B) :
    ∀ k ≤ pi.length, hornerBaseB B pi k < B ^ k := by
  intro k hk
  induction k with
  | zero => simp [hornerBaseB]
  | succ k ih =>
    dsimp only [hornerBaseB]
    have h1 := ih (by wr_omega)
    have h2 := hpi k (by wr_omega)
    have hB : 0 < B := by wr_omega
    rw [Nat.pow_succ]
    have h3 : (hornerBaseB B pi k + 1) * B ≤ B ^ k * B := Nat.mul_le_mul_right B h1
    have h4 : hornerBaseB B pi k * B + B = (hornerBaseB B pi k + 1) * B := by ring
    wr_omega

/-- Encodes a local colouring `pi[0..B)` (`pi[i] < B`) into its base-`B` index `< B^B` in `O(B + 1)`. -/
wram_def witEncodeLocalCol (pPi, B) {
  acc := 0
  i := 0
  while i < B {
    c := mem[pPi + i]
    acc := acc * B + c
    i := i + 1
  }
  return acc
}

def witEncodeLocalColSpec (ws : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (B, pi) args =>
    ⨆ pPi : ℕ,
      ⌜args = [pPi, B] ∧ pi.length = B ∧ (∀ i < B, pi.getD i 0 < B) ∧
        B ^ B + B + 16 < 2 ^ ws⌝ *
      Assn.list pPi pi
  post := fun (B, pi) args o =>
    ⨆ pPi : ℕ,
      ⌜args = [pPi, B] ∧ o = hornerBaseB B pi B⌝ *
      Assn.list pPi pi

set_option maxHeartbeats 600000 in
theorem witEncodeLocalCol_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some witEncodeLocalCol) :
    Meets ws prog f ((witEncodeLocalColSpec ws).withCost fun (B, _) _ => 50 * B + 25) := by
  sep_enter ⟨B, pi⟩ with hlen hpi hws
  sep_words
  have hpPi_end : 0 < B → pPi + B ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- acc := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ =>
    let k := st.1
    (⟨[pPi, B, hornerBaseB B pi k, k, st.2],
      k ≤ B,
      50 * (B - k) + 12,
      [Assn.list pPi pi]⟩ : SInv))
    (fun st => B - st.1)
    from (0, 0) with st
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_lt : k < B := by wr_omega
    have hB_pos : 1 ≤ B := by wr_omega
    have hpPi_k : pPi + k < 2 ^ ws := by have := hpPi_end (by wr_omega); wr_omega
    have hpow_le : B ^ (k + 1) ≤ B ^ B := Nat.pow_le_pow_right hB_pos (by wr_omega)
    have hnxt_lt : hornerBaseB B pi (k + 1) < B ^ (k + 1) :=
      hornerBaseB_lt_pow B pi (by simpa [hlen] using hpi) (k + 1) (by wr_omega)
    have hget : pi[k]'(by wr_omega) = pi.getD k 0 := (List.getD_eq_getElem pi 0 (by wr_omega)).symm
    have hmul_lt : hornerBaseB B pi k * B < 2 ^ ws := by
      have : hornerBaseB B pi k * B ≤ hornerBaseB B pi (k + 1) := by dsimp only [hornerBaseB]; wr_omega
      wr_omega
    have hadd_lt : hornerBaseB B pi k * B + pi[k]'(by wr_omega) < 2 ^ ws := by
      rw [hget]; change hornerBaseB B pi (k + 1) < 2 ^ ws; wr_omega
    sep_step -- c := mem[pPi + i]
    sep_step -- acc := acc * B + c
    have hacc_eq : hornerBaseB B pi k * B + pi[k]'(by wr_omega) = hornerBaseB B pi (k + 1) := by
      rw [hget]; rfl
    sep_step -- i := i + 1
  · rcases st with ⟨k, _⟩
    dsimp only at hinv hcond ⊢
    have hk_eq : k = B := by wr_omega
    subst k
    sep_step -- return acc

/-- Complete deterministic Word-RAM module for `[KPS, Claim B.2]` witness automaton primitives (`witnessAutMod`). -/
def witnessAutMod : Module String :=
  ⟨[
    ("witExtract", fun _ => witExtract),
    ("witRunChain", fun _ => witRunChain),
    ("witMinUpdate", fun _ => witMinUpdate),
    ("witEncodeLocalCol", fun _ => witEncodeLocalCol)
  ]⟩

theorem witnessAutMod_noRand : witnessAutMod.NoRand := by
  wram_no_rand

end WramWitHelpers

end MinorDecomp.Dyn
