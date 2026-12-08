module

public import MinorDecomp.Folio.LiftLocalAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Decomposed `extractLocalRow` (`extractLocalRow_meets`, Lemma 14.2)

Decomposes the local row extractor into six small single-purpose procedures (`buildTrMatProg`,
`bfsMarkPartProg`, `findLocalPartsProg`, `collectPadPortsProg`, `emitLocalEdgesProg`,
`emitLocalLabelsProg`) and proves `extractLocalRowDecomp_meets` matching `extractLocalRowSpec`
from `LiftLocalAlgo.lean`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers for flat pair lists and adjacency matrices -/

theorem pairFlat_length (es : List (ℕ × ℕ)) : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons _ t ih => simp [ih]; wr_omega

theorem pairFlat_getElem_1 (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (es.flatMap fun e => [e.1, e.2])[j + j]'(by rw [pairFlat_length]; wr_omega) = (es[j]'hj).1 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons _ t ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < t.length := by simpa using hj
      have := ih hj'
      simpa [List.flatMap_cons, show (j + 1) + (j + 1) = (j + j + 1) + 1 by wr_omega] using this

theorem pairFlat_getElem_2 (es : List (ℕ × ℕ)) {j : ℕ} (hj : j < es.length) :
    (es.flatMap fun e => [e.1, e.2])[j + j + 1]'(by rw [pairFlat_length]; wr_omega) = (es[j]'hj).2 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons _ t ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < t.length := by simpa using hj
      have := ih hj'
      simpa [List.flatMap_cons, show (j + 1) + (j + 1) + 1 = ((j + j + 1) + 1) + 1 by wr_omega] using this

/-- Soundness + completeness predicate for a flat `n_i × n_i` adjacency matrix of `localPairGraph`. -/
def IsLocalPairMat (n_i : ℕ) (trEdges : List (ℕ × ℕ)) (mat : List ℕ) : Prop :=
  mat.length = n_i * n_i ∧
  ∀ u < n_i, ∀ v < n_i,
    (mat.getD (u * n_i + v) 0 = 1 ↔ (localPairGraph n_i trEdges).Adj u v) ∧
    (mat.getD (u * n_i + v) 0 = 0 ∨ mat.getD (u * n_i + v) 0 = 1)

private lemma nat_mul_add_inj {n u₁ v₁ u₂ v₂ : ℕ} (hv₁ : v₁ < n) (hv₂ : v₂ < n)
    (h : u₁ * n + v₁ = u₂ * n + v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 : u₁ = u₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (u₁ + 1) * n ≤ u₂ * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    · have : (u₂ + 1) * n ≤ u₁ * n := Nat.mul_le_mul_right n (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  subst h1; exact ⟨rfl, by wr_omega⟩

/-! ## Section 2: `buildTrMatProg` -/

wram_def buildTrMatProg (fillP : ℕ) (n_i, trLen, trPtr, trMat) {
  nn := n_i * n_i
  x := fillP(trMat, nn, 0)
  j := 0
  while j < trLen {
    w1 := mem[trPtr + j + j]
    w2 := mem[trPtr + j + j + 1]
    if w1 == w2 {
      skip
    } else {
      mem[trMat + w1 * n_i + w2] := 1
      mem[trMat + w2 * n_i + w1] := 1
    }
    j := j + 1
  }
  return 0
}

def buildTrMatSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n_i, trEdges) args => ⨆ (trPtr : ℕ) (trMat : ℕ),
    let trFlat := trEdges.flatMap fun e => [e.1, e.2]
    ⌜args = [n_i, trEdges.length, trPtr, trMat] ∧
      (∀ e ∈ trEdges, e.1 < n_i ∧ e.2 < n_i) ∧
      trPtr + trFlat.length < 2 ^ w ∧ trMat + n_i * n_i < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w ∧ 2 * trEdges.length + 4 < 2 ^ w⌝ *
    Assn.list trPtr trFlat *
    Assn.block trMat (n_i * n_i)
  post := fun (n_i, trEdges) args res => ⨆ (trPtr : ℕ) (trMat : ℕ) (mat : List ℕ),
    let trFlat := trEdges.flatMap fun e => [e.1, e.2]
    ⌜args = [n_i, trEdges.length, trPtr, trMat] ∧ res = 0 ∧
      IsLocalPairMat n_i trEdges mat⌝ *
    Assn.list trPtr trFlat *
    Assn.list trMat mat

def buildTrMatCost (n_i trLen : ℕ) : ℕ := 16 * (n_i * n_i) + 60 * trLen + 60

set_option maxHeartbeats 800000 in
theorem buildTrMat_meets {w : ℕ} {prog : Program} {f fillP : ℕ}
    (hp : prog.procs[f]? = some (buildTrMatProg fillP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w prog f ((buildTrMatSpec w).withCost fun x _ => buildTrMatCost x.1 x.2.length) := by
  sep_enter ⟨n_i, trEdges⟩ with htr_lt htrW hmatW hnnW h2trW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hflat_len : (trEdges.flatMap fun e => [e.1, e.2]).length = 2 * trEdges.length := pairFlat_length trEdges
  refine se_unpack_block (pre := [Assn.list trPtr (trEdges.flatMap fun e => [e.1, e.2])])
    (post := []) fun mat0 hmat0 => ?_
  sep_step -- nn := n_i * n_i
  sep_step from (mat0, 0) -- fillP(trMat, nn, 0)
  sep_step -- j := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ) =>
      let j := st.1; let w1_ := st.2.1; let w2_ := st.2.2.1; let mat := st.2.2.2
      ⟨[n_i, trEdges.length, trPtr, trMat, n_i * n_i, 0, j, w1_, w2_],
       j ≤ trEdges.length ∧ IsLocalPairMat n_i (trEdges.take j) mat,
       60 * (trEdges.length - j) + 20,
       [Assn.list trPtr (trEdges.flatMap fun e => [e.1, e.2]), Assn.list trMat mat]⟩)
    (fun st => trEdges.length - st.1)
    from (0, 0, 0, List.replicate mat0.length 0)
    with ⟨j, w1_, w2_, mat⟩
  · have hj_lt : j < trEdges.length := by wr_omega
    obtain ⟨hmat_len, hmat_spec⟩ := hinv_1
    wr_set ej := trEdges[j]'hj_lt
    have hej_lt := htr_lt ej (List.getElem_mem hj_lt)
    have hp1 := pairFlat_getElem_1 trEdges hj_lt
    have hp2 := pairFlat_getElem_2 trEdges hj_lt
    have htake : ∀ e, e ∈ trEdges.take (j + 1) ↔ e ∈ trEdges.take j ∨ e = ej := fun e => by
      rw [List.take_succ_eq_append_getElem hj_lt, List.mem_append, List.mem_singleton]
    sep_step -- w1
    have hw1_eq : w1 = ej.1 := by rw [hw1_1]; convert hp1 using 2
    subst hw1_eq
    sep_step -- w2
    have hw2_eq : w2 = ej.2 := by rw [hw2]; convert hp2 using 2
    subst hw2_eq
    sep_step -- if w1 == w2
    · sep_step -- skip
      sep_step -- j := j + 1
      · refine ⟨hmat_len, fun u hu v hv => ⟨?_, (hmat_spec u hu v hv).2⟩⟩
        rw [(hmat_spec u hu v hv).1]
        constructor
        · rintro ⟨hne, hu', hv', e, he, hcases⟩
          exact ⟨hne, hu', hv', e, (htake e).mpr (Or.inl he), hcases⟩
        · rintro ⟨hne, hu', hv', e, he, hcases⟩
          rcases (htake e).mp he with hold | rfl
          · exact ⟨hne, hu', hv', e, hold, hcases⟩
          · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> wr_omega
    · have hne_e : ej.1 ≠ ej.2 := by wr_omega
      have hidx1 : ej.1 * n_i + ej.2 < n_i * n_i := by wr_nlinarith
      have hidx2 : ej.2 * n_i + ej.1 < n_i * n_i := by wr_nlinarith
      have hidx1_w : trMat + ej.1 * n_i + ej.2 < 2 ^ w := by wr_omega
      have hidx2_w : trMat + ej.2 * n_i + ej.1 < 2 ^ w := by wr_omega
      sep_step -- reassociate seq
      sep_step -- mem[trMat + w1 * n_i + w2] := 1
      sep_step -- mem[trMat + w2 * n_i + w1] := 1
      sep_step -- j := j + 1
      · refine ⟨by simp [hmat_len], fun u hu v hv => ?_⟩
        have hidx_uv : u * n_i + v < n_i * n_i := by wr_nlinarith
        rw [List.getD_eq_getElem _ _ (by simp [hmat_len]; exact hidx_uv)]
        by_cases h2 : u * n_i + v = ej.2 * n_i + ej.1
        · obtain ⟨rfl, rfl⟩ := nat_mul_add_inj hv hej_lt.1 h2
          rw [List.getElem_set_self (by simp [hmat_len]; wr_omega)]
          exact ⟨⟨fun _ => ⟨hne_e.symm, hej_lt.2, hej_lt.1, ej, (htake ej).mpr (Or.inr rfl), Or.inr ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, Or.inr rfl⟩
        · rw [List.getElem_set_ne (by wr_omega)]
          by_cases h1 : u * n_i + v = ej.1 * n_i + ej.2
          · obtain ⟨rfl, rfl⟩ := nat_mul_add_inj hv hej_lt.2 h1
            rw [List.getElem_set_self (by simp [hmat_len]; wr_omega)]
            exact ⟨⟨fun _ => ⟨hne_e, hej_lt.1, hej_lt.2, ej, (htake ej).mpr (Or.inr rfl), Or.inl ⟨rfl, rfl⟩⟩, fun _ => rfl⟩, Or.inr rfl⟩
          · rw [List.getElem_set_ne (by wr_omega)]
            have hold := hmat_spec u hu v hv
            rw [List.getD_eq_getElem _ _ (by wr_omega)] at hold
            refine ⟨?_, hold.2⟩
            rw [hold.1]
            constructor
            · rintro ⟨hne, hu', hv', e, he, hcases⟩
              exact ⟨hne, hu', hv', e, (htake e).mpr (Or.inl he), hcases⟩
            · rintro ⟨hne, hu', hv', e, he, hcases⟩
              rcases (htake e).mp he with hold' | rfl
              · exact ⟨hne, hu', hv', e, hold', hcases⟩
              · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact absurd rfl h1
                · exact absurd rfl h2
  · have hjeq : j = trEdges.length := by wr_omega
    subst hjeq
    have hinv_full : IsLocalPairMat n_i trEdges mat := by simpa [List.take_length] using hinv_1
    sep_step -- return 0
  · unfold buildTrMatCost; rw [hmat0]; push_cast; wr_omega
  · refine ⟨by simp [hmat0], fun u hu v hv => ?_⟩
    have hidx : u * n_i + v < n_i * n_i := by wr_nlinarith
    rw [List.getD_eq_getElem _ _ (by simp [hmat0]; exact hidx), List.getElem_replicate]
    exact ⟨⟨by wr_omega, fun ⟨_, _, _, _, he, _⟩ => by simp at he⟩, Or.inl rfl⟩

/-! ## Section 3: `bfsScanRowProg` and `bfsMarkPartProg` -/

wram_def bfsScanRowProg (n_i, trMat, curV, partId, partOfOut, que, qT) {
  y := 0
  while y < n_i {
    eVal := mem[trMat + curV * n_i + y]
    if eVal == 1 {
      py := mem[partOfOut + y]
      if py == n_i {
        mem[partOfOut + y] := partId
        mem[que + qT] := y
        qT := qT + 1
      } else {
        skip
      }
    } else {
      skip
    }
    y := y + 1
  }
  return qT
}

wram_def bfsMarkPartProg (scanP : ℕ) (n_i, trMat, startV, partId, partOfOut, que) {
  mem[partOfOut + startV] := partId
  mem[que] := startV
  qH := 0
  qT := 1
  while qH < qT {
    curV := mem[que + qH]
    qH := qH + 1
    qT := scanP(n_i, trMat, curV, partId, partOfOut, que, qT)
  }
  return 0
}

def bfsMarkPartSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (n_i, trEdges, mat, startV, partId, partOf0) args =>
    ⨆ (trMat : ℕ) (partOfOut : ℕ) (que : ℕ),
    ⌜args = [n_i, trMat, startV, partId, partOfOut, que] ∧
      IsLocalPairMat n_i trEdges mat ∧
      startV < n_i ∧ partId < n_i ∧
      partOf0.length = n_i ∧ partOf0.getD startV n_i = n_i ∧
      (∀ u < n_i, partOf0.getD u n_i < partId ∨ partOf0.getD u n_i = n_i) ∧
      (∀ u < n_i, ∀ v < n_i, (localPairGraph n_i trEdges).Adj u v →
        partOf0.getD u n_i < partId → partOf0.getD v n_i = partOf0.getD u n_i) ∧
      trMat + n_i * n_i < 2 ^ w ∧ partOfOut + n_i < 2 ^ w ∧ que + n_i < 2 ^ w ∧
      n_i * n_i + 4 < 2 ^ w⌝ *
    Assn.list trMat mat *
    Assn.list partOfOut partOf0 *
    Assn.block que n_i
  post := fun (n_i, trEdges, mat, startV, partId, partOf0) args res =>
    ⨆ (trMat : ℕ) (partOfOut : ℕ) (que : ℕ) (partOf1 : List ℕ),
    ⌜args = [n_i, trMat, startV, partId, partOfOut, que] ∧ res = 0 ∧
      partOf1.length = n_i ∧
      partOf1.getD startV n_i = partId ∧
      (∀ u < n_i, partOf1.getD u n_i < partId + 1 ∨ partOf1.getD u n_i = n_i) ∧
      (∀ u < n_i, partOf0.getD u n_i < partId → partOf1.getD u n_i = partOf0.getD u n_i) ∧
      (∀ u < n_i, partOf1.getD u n_i < partId → partOf0.getD u n_i = partOf1.getD u n_i) ∧
      (∀ u < n_i, partOf1.getD u n_i = partId → partOf0.getD u n_i = n_i) ∧
      (∀ u < n_i, ∀ hps : partOf1.getD startV n_i = partId, ∀ hpu : partOf1.getD u n_i = partId,
        ∀ hs : startV < n_i, ∀ hu : u < n_i,
        ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ partOf1.getD x n_i = partId}).Reachable
          ⟨startV, hs, hps⟩ ⟨u, hu, hpu⟩) ∧
      (∀ u < n_i, ∀ v < n_i, (localPairGraph n_i trEdges).Adj u v →
        partOf1.getD u n_i < partId + 1 → partOf1.getD v n_i = partOf1.getD u n_i)⌝ *
    Assn.list trMat mat *
    Assn.list partOfOut partOf1 *
    Assn.block que n_i

def bfsMarkPartCost (n_i : ℕ) : ℕ := 65 * (n_i * n_i) + 50 * n_i + 50

structure BfsPartInv (n_i : ℕ) (trEdges : List (ℕ × ℕ)) (startV partId : ℕ)
    (hstart : startV < n_i) (partOf0 : List ℕ) (qH qT : ℕ) (poL qL : List ℕ) : Prop where
  q_nd : (qL.take qT).Nodup
  q_lt : ∀ x ∈ qL.take qT, x < n_i
  q0 : qL.getD 0 0 = startV
  po_s : poL.getD startV n_i = partId
  po_vals : ∀ u < n_i, poL.getD u n_i < partId + 1 ∨ poL.getD u n_i = n_i
  po_iff : ∀ u < n_i, (poL.getD u n_i = partId ↔ u ∈ qL.take qT)
  po_pres : ∀ u < n_i, partOf0.getD u n_i < partId → poL.getD u n_i = partOf0.getD u n_i
  po_old : ∀ u < n_i, poL.getD u n_i < partId → partOf0.getD u n_i = poL.getD u n_i
  po_new : ∀ u < n_i, poL.getD u n_i = partId → partOf0.getD u n_i = n_i
  po_reach : ∀ u (hu : u < n_i), ∀ hps : poL.getD startV n_i = partId, ∀ hpu : poL.getD u n_i = partId,
    ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ poL.getD x n_i = partId}).Reachable
      ⟨startV, hstart, hps⟩ ⟨u, hu, hpu⟩
  closed_qH : ∀ s < qH, ∀ v < n_i, (localPairGraph n_i trEdges).Adj (qL.getD s 0) v → poL.getD v n_i = partId

private lemma bfsPartInv_push {n_i : ℕ} {trEdges : List (ℕ × ℕ)} {startV partId : ℕ}
    {hstart : startV < n_i} {partOf0 : List ℕ} {qH qT2 curV y : ℕ} {po2 q2 : List ℕ}
    (hinv : BfsPartInv n_i trEdges startV partId hstart partOf0 qH qT2 po2 q2)
    (hpid : partId < n_i) (h1qT : 1 ≤ qT2) (hqH1 : qH + 1 ≤ qT2) (hqT2_lt : qT2 < n_i)
    (hpo_len : po2.length = n_i) (hq_len : q2.length = n_i)
    (hcurV_lt : curV < n_i) (hcurV_q : q2.getD qH 0 = curV)
    (hy_lt : y < n_i) (hy_un : po2.getD y n_i = n_i) (hp0_y : partOf0.getD y n_i = n_i)
    (hadj_cy : (localPairGraph n_i trEdges).Adj curV y)
    (hclosed_y : ∀ v < y, (localPairGraph n_i trEdges).Adj curV v → po2.getD v n_i = partId) :
    BfsPartInv n_i trEdges startV partId hstart partOf0 qH (qT2 + 1) (po2.set y partId) (q2.set qT2 y) ∧
    (∀ v < y + 1, (localPairGraph n_i trEdges).Adj curV v → (po2.set y partId).getD v n_i = partId) := by
  wr_set po3 := po2.set y partId
  wr_set q3 := q2.set qT2 y
  have hy_not : y ∉ q2.take qT2 := fun hm => by have := (hinv.po_iff y hy_lt).mpr hm; wr_omega
  have hq3_take : q3.take (qT2 + 1) = q2.take qT2 ++ [y] := by
    apply List.ext_getElem (by simp [q3, hq_len]; wr_omega)
    intro i hi _
    simp only [List.getElem_take]
    by_cases hi2 : i < qT2
    · rw [List.getElem_append_left (by simp [hq_len]; wr_omega), List.getElem_take, List.getElem_set_ne (by wr_omega)]
    · have hi_eq : i = qT2 := by simp [q3, hq_len] at hi; wr_omega
      subst i
      rw [List.getElem_append_right (by simp [hq_len])]
      have hset_s : q3[qT2]'(by simp [q3, hq_len]; exact hqT2_lt) = y := List.getElem_set_self (by simp [hq_len]; exact hqT2_lt)
      simp [hset_s, List.length_take_of_le (by wr_omega : qT2 ≤ q2.length)]
  have hcurV_in_q2 : curV ∈ q2.take qT2 := by
    have hget : (q2.take qT2)[qH]'(by simp [hq_len]; wr_omega) = q2[qH]'(by wr_omega) := List.getElem_take
    rw [← hcurV_q, List.getD_eq_getElem _ _ (by wr_omega), ← hget]; exact List.getElem_mem _
  have hcurV_po2 : po2.getD curV n_i = partId := (hinv.po_iff curV hcurV_lt).mpr hcurV_in_q2
  have hpo3_of_po2 : ∀ {x : ℕ}, x < n_i → po2.getD x n_i = partId → po3.getD x n_i = partId := fun {x} hx hpx => by
    rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hx)]
    by_cases hxy : x = y
    · subst hxy; exact List.getElem_set_self (by wr_omega)
    · rw [List.getElem_set_ne (by wr_omega)]; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hpx
  have hreach_lift : ∀ {u : ℕ} (hu : u < n_i) (hpu : po2.getD u n_i = partId),
      ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ po3.getD x n_i = partId}).Reachable
        ⟨startV, hstart, hpo3_of_po2 hstart hinv.po_s⟩ ⟨u, hu, hpo3_of_po2 hu hpu⟩ := fun hu hpu => by
    obtain ⟨wk⟩ := hinv.po_reach _ hu hinv.po_s hpu
    have hwalk : ∀ {a b : {x : ℕ | x < n_i ∧ po2.getD x n_i = partId}},
        ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ po2.getD x n_i = partId}).Walk a b →
        ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ po3.getD x n_i = partId}).Reachable
          ⟨a.1, a.2.1, hpo3_of_po2 a.2.1 a.2.2⟩ ⟨b.1, b.2.1, hpo3_of_po2 b.2.1 b.2.2⟩ := by
      intro a b w0; induction w0 with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q _ hpq _ ih =>
        have hstep : ((localPairGraph n_i trEdges).induce {x : ℕ | x < n_i ∧ po3.getD x n_i = partId}).Adj
            ⟨p.1, p.2.1, hpo3_of_po2 p.2.1 p.2.2⟩ ⟨q.1, q.2.1, hpo3_of_po2 q.2.1 q.2.2⟩ := hpq
        exact hstep.reachable.trans ih
    exact hwalk wk
  refine ⟨{
    q_nd := by
      rw [hq3_take, List.nodup_append]
      exact ⟨hinv.q_nd, List.nodup_singleton _, fun a ha b hb => by simp at hb; subst hb; intro heq; subst heq; exact hy_not ha⟩
    q_lt := fun x hx => by
      rw [hq3_take, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hinv.q_lt x h
      · exact hy_lt
    q0 := by
      rw [List.getD_eq_getElem _ _ (by simp [q3, hq_len]; wr_omega), List.getElem_set_ne (by wr_omega)]
      have := hinv.q0; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    po_s := hpo3_of_po2 hstart hinv.po_s
    po_vals := fun u hu => by
      rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu)]
      by_cases huy : u = y
      · subst huy; dsimp only [po3]; rw [List.getElem_set_self (by simp [hpo_len]; exact hu)]; left; wr_omega
      · rw [List.getElem_set_ne (by wr_omega)]; have := hinv.po_vals u hu; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    po_iff := fun u hu => by
      rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu)]
      by_cases huy : u = y
      · subst huy; dsimp only [po3]; rw [List.getElem_set_self (by simp [hpo_len]; exact hu), hq3_take]
        exact ⟨fun _ => List.mem_append_right _ (List.mem_singleton_self _), fun _ => rfl⟩
      · rw [List.getElem_set_ne (by wr_omega), hq3_take, List.mem_append, List.mem_singleton]
        have := hinv.po_iff u hu; rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
        rw [this]; exact ⟨Or.inl, fun h => h.resolve_right huy⟩
    po_pres := fun u hu hp0u => by
      have huy : u ≠ y := fun heq => by subst heq; wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu), List.getElem_set_ne (by wr_omega)]
      have := hinv.po_pres u hu hp0u; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    po_old := fun u hu hp3u => by
      rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu)] at hp3u
      by_cases huy : u = y
      · subst huy; dsimp only [po3] at hp3u; rw [List.getElem_set_self (by rw [List.length_set, hpo_len]; exact hu)] at hp3u; wr_omega
      · rw [List.getElem_set_ne (by wr_omega)] at hp3u
        rw [List.getD_eq_getElem po3 n_i (by rw [List.length_set, hpo_len]; exact hu), List.getElem_set_ne (by wr_omega)]
        have := hinv.po_old u hu (by rwa [List.getD_eq_getElem po2 n_i (by wr_omega)])
        rwa [List.getD_eq_getElem po2 n_i (by wr_omega)] at this
    po_new := fun u hu hp3u => by
      rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu)] at hp3u
      by_cases huy : u = y
      · subst huy; exact hp0_y
      · rw [List.getElem_set_ne (by wr_omega)] at hp3u
        exact hinv.po_new u hu (by rwa [List.getD_eq_getElem _ _ (by wr_omega)])
    po_reach := fun u hu _ hpu => by
      by_cases huy : u = y
      · subst huy; exact (hreach_lift hcurV_lt hcurV_po2).trans (SimpleGraph.Adj.reachable hadj_cy)
      · have hpu2 : po2.getD u n_i = partId := by
          rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hu), List.getElem_set_ne (by wr_omega)] at hpu
          rwa [List.getD_eq_getElem _ _ (by wr_omega)]
        exact hreach_lift hu hpu2
    closed_qH := fun s hs v hv hadj => by
      have hq_eq : q3.getD s 0 = q2.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [q3, hq_len]; wr_omega), List.getElem_set_ne (by wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      rw [hq_eq] at hadj
      exact hpo3_of_po2 hv (hinv.closed_qH s hs v hv hadj) }, fun v hv hadj => by
    by_cases hvy : v = y
    · subst hvy; rw [List.getD_eq_getElem _ _ (by simp [po3, hpo_len]; exact hy_lt)]
      exact List.getElem_set_self (by simp [hpo_len]; exact hy_lt)
    · exact hpo3_of_po2 (by wr_omega) (hclosed_y v (by wr_omega) hadj)⟩

def bfsScanRowCost (n_i : ℕ) : ℕ := 60 * n_i + 30

def bfsScanRowSpec (w : ℕ) :
    Spec (ℕ × List (ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (n_i, trEdges, mat, startV, partId, curV, partOf0, qH, qT0, po0, q0) args =>
    ⨆ (trMat : ℕ) (partOfOut : ℕ) (que : ℕ),
    ⌜args = [n_i, trMat, curV, partId, partOfOut, que, qT0] ∧
      IsLocalPairMat n_i trEdges mat ∧
      ∃ hstart : startV < n_i,
        partId < n_i ∧ curV < n_i ∧ 1 ≤ qT0 ∧ qH + 1 ≤ qT0 ∧ qT0 ≤ n_i ∧
        partOf0.length = n_i ∧ po0.length = n_i ∧ q0.length = n_i ∧
        q0.getD qH 0 = curV ∧
        (∀ u < n_i, partOf0.getD u n_i < partId ∨ partOf0.getD u n_i = n_i) ∧
        (∀ u < n_i, ∀ v < n_i, (localPairGraph n_i trEdges).Adj u v →
          partOf0.getD u n_i < partId → partOf0.getD v n_i = partOf0.getD u n_i) ∧
        BfsPartInv n_i trEdges startV partId hstart partOf0 qH qT0 po0 q0 ∧
        trMat + n_i * n_i < 2 ^ w ∧ partOfOut + n_i < 2 ^ w ∧ que + n_i < 2 ^ w ∧
        n_i * n_i + 4 < 2 ^ w⌝ *
    Assn.list trMat mat *
    Assn.list partOfOut po0 *
    Assn.list que q0
  post := fun (n_i, trEdges, _mat, startV, partId, curV, partOf0, qH, qT0, _po0, _q0) args qT1 =>
    ⨆ (trMat : ℕ) (partOfOut : ℕ) (que : ℕ) (po1 : List ℕ) (q1 : List ℕ),
    ⌜args = [n_i, trMat, curV, partId, partOfOut, que, qT0] ∧
      ∃ hstart : startV < n_i,
        1 ≤ qT1 ∧ qH + 1 ≤ qT1 ∧ qT1 ≤ n_i ∧ po1.length = n_i ∧ q1.length = n_i ∧
        BfsPartInv n_i trEdges startV partId hstart partOf0 (qH + 1) qT1 po1 q1⌝ *
    Assn.list trMat _mat *
    Assn.list partOfOut po1 *
    Assn.list que q1

set_option maxHeartbeats 800000 in
theorem bfsScanRow_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bfsScanRowProg) :
    Meets w prog f ((bfsScanRowSpec w).withCost fun x _ => bfsScanRowCost x.1) := by
  sep_enter ⟨n_i, trEdges, mat, startV, partId, curV, partOf0, qH, qT0, po0, q0⟩ with hmat hpack
  obtain ⟨hstart, hpid, hcurV_lt, h1qT0, hqH1, hqT0_le, hp0_len, hpo0_len, hq0_len, hcurV_q0,
    hp0_vals', hp0_cl', hinv0, htrW, hpoW, hqueW, hnnW⟩ := hpack
  obtain ⟨hmat_len, hmat_spec⟩ := hmat
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hni_w : n_i + 2 < 2 ^ w := by wr_nlinarith
  have hcurV_mem0 : curV ∈ q0.take qT0 := by
    have hget : (q0.take qT0)[qH]'(by simp [hq0_len]; wr_omega) = q0[qH]'(by wr_omega) := List.getElem_take
    rw [← hcurV_q0, List.getD_eq_getElem _ _ (by wr_omega), ← hget]; exact List.getElem_mem _
  have hcurV_p0 : partOf0.getD curV n_i = n_i := hinv0.po_new curV hcurV_lt ((hinv0.po_iff curV hcurV_lt).mpr hcurV_mem0)
  sep_step -- y := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let y := st.1; let qT := st.2.1; let eVal_ := st.2.2.1; let py_ := st.2.2.2.1
      let po := st.2.2.2.2.1; let q := st.2.2.2.2.2
      ⟨[n_i, trMat, curV, partId, partOfOut, que, qT, y, eVal_, py_],
       y ≤ n_i ∧ 1 ≤ qT ∧ qH + 1 ≤ qT ∧ qT ≤ n_i ∧ po.length = n_i ∧ q.length = n_i ∧
         q.getD qH 0 = curV ∧
         BfsPartInv n_i trEdges startV partId hstart partOf0 qH qT po q ∧
         (∀ v < y, (localPairGraph n_i trEdges).Adj curV v → po.getD v n_i = partId),
       60 * (n_i - y) + 20,
       [Assn.list trMat mat, Assn.list partOfOut po, Assn.list que q]⟩)
    (fun st => n_i - st.1)
    from (0, qT0, 0, 0, po0, q0)
    with ⟨y, qT, eVal_, py_, po, q⟩
  · have hy_lt : y < n_i := by wr_omega
    have hidx_cy : curV * n_i + y < n_i * n_i := by wr_nlinarith
    sep_step -- eVal := mem[trMat + curV * n_i + y]
    have heVal_get : eVal = mat.getD (curV * n_i + y) 0 := by
      rw [heVal]; symm; exact List.getD_eq_getElem mat 0 (by wr_omega)
    sep_step -- if eVal == 1
    · have hadj_cy : (localPairGraph n_i trEdges).Adj curV y :=
        (hmat_spec curV hcurV_lt y hy_lt).1.mp (by wr_omega)
      have hp0_y : partOf0.getD y n_i = n_i := by
        rcases hp0_vals' y hy_lt with hlt | heq
        · exfalso; have := hp0_cl' y hy_lt curV hcurV_lt hadj_cy.symm hlt; wr_omega
        · exact heq
      have hy_po : y < po.length := by wr_omega
      sep_step; sep_step -- py := mem[partOfOut + y]
      have hpy_get : po[y]'hy_po = po.getD y n_i := (List.getD_eq_getElem _ _ hy_po).symm
      sep_step -- if py == n_i
      · have hy_not : y ∉ q.take qT := fun hm => by
          have := (hinv_7.po_iff y hy_lt).mpr hm; wr_omega
        have hqT_lt : qT < n_i := by
          have hsub : (q.take qT).toFinset ⊂ Finset.range n_i := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨fun x hx => Finset.mem_range.mpr (hinv_7.q_lt x (List.mem_toFinset.mp hx)), ?_⟩
            intro heq
            have : y ∈ (q.take qT).toFinset := by rw [heq]; exact Finset.mem_range.mpr hy_lt
            exact hy_not (List.mem_toFinset.mp this)
          have hcard := Finset.card_lt_card hsub
          rw [List.toFinset_card_of_nodup hinv_7.q_nd, List.length_take_of_le (by wr_omega), Finset.card_range] at hcard
          exact hcard
        have hqT_q : qT < q.length := by wr_omega
        sep_step; sep_step -- mem[partOfOut + y] := partId
        sep_step; sep_step -- mem[que + qT] := y
        sep_step -- qT := qT + 1
        sep_step -- y := y + 1
        · rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_ne (by wr_omega)]
          rwa [← List.getD_eq_getElem _ _ (by wr_omega)]
        · exact (bfsPartInv_push hinv_7 hpid (by wr_omega) (by wr_omega) hqT_lt (by wr_omega) (by wr_omega)
            hcurV_lt hinv_6 hy_lt (by wr_omega) hp0_y hadj_cy hinv_8).1
        · exact (bfsPartInv_push hinv_7 hpid (by wr_omega) (by wr_omega) hqT_lt (by wr_omega) (by wr_omega)
            hcurV_lt hinv_6 hy_lt (by wr_omega) hp0_y hadj_cy hinv_8).2
      · sep_step -- skip
        sep_step -- y := y + 1
        · intro v hv hadj
          by_cases hvy : v = y
          · subst hvy
            rcases hinv_7.po_vals v hy_lt with hlt | heq
            · by_cases hlt' : po.getD v n_i < partId
              · exfalso; have := hinv_7.po_old v hy_lt hlt'; wr_omega
              · wr_omega
            · wr_omega
          · exact hinv_8 v (by wr_omega) hadj
    · sep_step -- skip
      sep_step -- y := y + 1
      · intro v hv hadj
        by_cases hvy : v = y
        · subst hvy
          have := (hmat_spec curV hcurV_lt v hy_lt).1.mpr hadj; wr_omega
        · exact hinv_8 v (by wr_omega) hadj
  · have hyeq : y = n_i := by wr_omega
    subst hyeq
    sep_step -- return qT
    · exact ⟨hstart, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
        { q_nd := hinv_7.q_nd, q_lt := hinv_7.q_lt, q0 := hinv_7.q0,
          po_s := hinv_7.po_s, po_vals := hinv_7.po_vals, po_iff := hinv_7.po_iff,
          po_pres := hinv_7.po_pres, po_old := hinv_7.po_old, po_new := hinv_7.po_new,
          po_reach := hinv_7.po_reach,
          closed_qH := fun s hs v hv hadj => by
            by_cases hsq : s = qH
            · subst hsq; rw [hinv_6] at hadj; exact hinv_8 v hv hadj
            · exact hinv_7.closed_qH s (by wr_omega) v hv hadj }⟩
  · unfold bfsScanRowCost; push_cast; wr_omega

set_option maxHeartbeats 800000 in
theorem bfsMarkPart_meets {w : ℕ} {prog : Program} {f scanP : ℕ}
    (hp : prog.procs[f]? = some (bfsMarkPartProg scanP))
    (hscan : Meets w prog scanP ((bfsScanRowSpec w).withCost fun x _ => bfsScanRowCost x.1)) :
    Meets w prog f ((bfsMarkPartSpec w).withCost fun x _ => bfsMarkPartCost x.1) := by
  sep_enter ⟨n_i, trEdges, mat, startV, partId, partOf0⟩ with hmat hstart hpid hp0_len hp0_s' hp0_vals' hp0_cl' htrW hpoW hqueW hnnW
  obtain ⟨hmat_len, hmat_spec⟩ := hmat
  have hp0_s : partOf0[startV]'(by wr_omega) = n_i := by rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hp0_s'
  have hp0_vals : ∀ u (hu : u < n_i), partOf0[u]'(by wr_omega) < partId ∨ partOf0[u]'(by wr_omega) = n_i := fun u hu => by
    have := hp0_vals' u hu; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hni_w : n_i + 2 < 2 ^ w := by wr_nlinarith
  refine se_unpack_block (pre := [Assn.list trMat mat, Assn.list partOfOut partOf0])
    (post := []) fun que0 hque0 => ?_
  sep_step -- mem[partOfOut + startV] := partId
  sep_step -- mem[que] := startV
  sep_step -- qH := 0
  sep_step -- qT := 1
  wr_set poInit := partOf0.set startV partId
  wr_set qInit := que0.set 0 startV
  have hpoInit_len : poInit.length = n_i := by simp [poInit, hp0_len]
  have hqInit_len : qInit.length = n_i := by simp [qInit, hque0]
  have hmem_take : ∀ {l : List ℕ} {i n : ℕ}, i < n → i < l.length → l.getD i 0 ∈ l.take n := by
    intro l i n h1 h2
    have hget : (l.take n)[i]'(by simp; wr_omega) = l[i]'h2 := List.getElem_take
    rw [List.getD_eq_getElem _ _ h2, ← hget]; exact List.getElem_mem _
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let qH := st.1; let qT := st.2.1; let curV_ := st.2.2.1
      let poL := st.2.2.2.1; let qL := st.2.2.2.2
      ⟨[n_i, trMat, startV, partId, partOfOut, que, qH, qT, curV_],
       1 ≤ qT ∧ qH ≤ qT ∧ qT ≤ n_i ∧ poL.length = n_i ∧ qL.length = n_i ∧
         BfsPartInv n_i trEdges startV partId hstart partOf0 qH qT poL qL,
       (n_i - qH) * (bfsScanRowCost n_i + 25) + 25,
       [Assn.list trMat mat, Assn.list partOfOut poL, Assn.list que qL]⟩)
    (fun st => n_i - st.1)
    from (0, 1, 0, poInit, qInit)
    with ⟨qH, qT, curV_, poL, qL⟩
  · have hqH_lt : qH < qT := by wr_omega
    have hcurV_mem : qL.getD qH 0 ∈ qL.take qT := hmem_take hqH_lt (by wr_omega)
    have hcurV_lt : qL.getD qH 0 < n_i := hinv_5.q_lt _ hcurV_mem
    sep_step -- curV := mem[que + qH]
    have hcurV_get : qL[qH]'(by wr_omega) = qL.getD qH 0 := (List.getD_eq_getElem qL 0 (by wr_omega)).symm
    sep_step -- qH := qH + 1
    sep_step from (n_i, trEdges, mat, startV, partId, qL[qH]'(by wr_omega), partOf0, qH, qT, poL, qL) -- qT := scanP(...)
    · exact ⟨hmat_len, hmat_spec⟩
    · exact ⟨hstart, hpid, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hp0_len, by wr_omega, by wr_omega,
        hcurV_get.symm, hp0_vals', hp0_cl', hinv_5, htrW, hpoW, hqueW, hnnW⟩
    · exact h.choose_spec.2.2.2.2.2
  · have hqHT : qH = qT := by wr_omega
    subst hqHT
    sep_apply (Assn.list_le_block hinv_4)
    sep_step -- return 0
    · have hnn : (0 : ℤ) ≤ ((n_i : ℤ) - ↑qH) * (↑(bfsScanRowCost n_i) + 25) := mul_nonneg (by wr_omega) (by wr_omega)
      wr_omega
    · exact hinv_5.po_s
    · exact hinv_5.po_vals
    · exact hinv_5.po_pres
    · exact hinv_5.po_old
    · exact hinv_5.po_new
    · exact fun u hu hps hpu _ _ => hinv_5.po_reach u hu hps hpu
    · intro u hu v hv hadj hlt
      by_cases hup : poL.getD u n_i = partId
      · have hu_in : u ∈ qL.take qH := (hinv_5.po_iff u hu).mp hup
        obtain ⟨s, hs, hqs⟩ := List.getElem_of_mem hu_in
        have hs_lt : s < qH := by rw [List.length_take_of_le (by wr_omega)] at hs; exact hs
        have hqs_eq : qL.getD s 0 = u := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          have ht : (qL.take qH)[s]'hs = qL[s]'(by wr_omega) := List.getElem_take
          exact ht.symm.trans hqs
        have hv_p := hinv_5.closed_qH s hs_lt v hv (by rwa [hqs_eq])
        wr_omega
      · have hu_lt : poL.getD u n_i < partId := by wr_omega
        have hp0_u : partOf0.getD u n_i = poL.getD u n_i := hinv_5.po_old u hu hu_lt
        have hp0_v := hp0_cl' u hu v hv hadj (by wr_omega)
        rw [hinv_5.po_pres v hv (by wr_omega), hp0_v, hp0_u]
  · unfold bfsMarkPartCost bfsScanRowCost
    have h0 : ((n_i : ℤ) - 0) * (60 * ↑n_i + 30 + 25) = 60 * (↑n_i * ↑n_i) + 55 * ↑n_i := by ring
    have hsq : (5 * (n_i : ℤ) : ℤ) ≤ 5 * (↑n_i * ↑n_i) := by wr_nlinarith
    push_cast; rw [h0]; wr_omega
  · have hqt1 : qInit.take 1 = [startV] := by
      cases h : que0 with | nil => rw [h] at hque0; simp at hque0; wr_omega | cons _ _ => simp [qInit, h]
    exact
      { q_nd := by rw [hqt1]; exact List.nodup_singleton startV
        q_lt := fun x hx => by rw [hqt1, List.mem_singleton] at hx; subst hx; exact hstart
        q0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_set_self (by simp [hque0]; wr_omega)
        po_s := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_set_self (by simp [hp0_len]; wr_omega)
        po_vals := fun u hu => by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          by_cases hus : u = startV
          · subst hus; rw [List.getElem_set_self (by simp [hp0_len]; wr_omega)]; left; wr_omega
          · rw [List.getElem_set_ne (by wr_omega)]
            rcases hp0_vals u hu with hlt | heq
            · left; wr_omega
            · right; exact heq
        po_iff := fun u hu => by
          rw [hqt1, List.mem_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
          by_cases hus : u = startV
          · subst hus; rw [List.getElem_set_self (by simp [hp0_len]; wr_omega)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
          · rw [List.getElem_set_ne (by wr_omega)]
            rcases hp0_vals u hu with hlt | heq <;> exact ⟨fun h => by wr_omega, fun h => absurd h hus⟩
        po_pres := fun u hu hlt => by
          have hus : u ≠ startV := fun heq => by subst heq; wr_omega
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
        po_old := fun u hu hlt => by
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hlt ⊢
          by_cases hus : u = startV
          · subst hus; rw [List.getElem_set_self (by simp [hp0_len]; wr_omega)] at hlt; wr_omega
          · rw [List.getElem_set_ne (by wr_omega)] at hlt
            symm; rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (by wr_omega)]
        po_new := fun u hu hpo => by
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hpo
          by_cases hus : u = startV
          · subst hus; exact hp0_s'
          · rw [List.getElem_set_ne (by wr_omega)] at hpo
            rcases hp0_vals u hu with hlt | heq <;> wr_omega
        po_reach := fun u hu _ hpo => by
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hpo
          by_cases hus : u = startV
          · subst hus; exact SimpleGraph.Reachable.refl _
          · rw [List.getElem_set_ne (by wr_omega)] at hpo
            rcases hp0_vals u hu with hlt | heq <;> wr_omega
        closed_qH := fun _ hs => by wr_omega }

end MinorDecomp
