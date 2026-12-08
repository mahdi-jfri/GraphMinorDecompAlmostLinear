module

public import MinorDecomp.Folio.TrimTreeCSRAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 4: `BfsSpanInv`, `bfsSpanScanProg`, and `bfsSpanningTreeProg` -/

/-- Bundled BFS spanning-tree loop invariant for `bfsSpanScanProg` and `bfsSpanningTreeProg`. -/
structure BfsSpanInv (G : Graph) (B E toL : List ℕ)
    (qH qT : ℕ) (visL queL tBuf : List ℕ) : Prop where
  bLen_pos : 0 < B.length
  qH_le : qH ≤ qT
  qT_pos : 1 ≤ qT
  qT_le : qT ≤ B.length
  vis_len : visL.length = B.length
  que_len : queL.length = B.length
  tBuf_len : tBuf.length = B.length
  que_nd : (queL.take qT).Nodup
  que_lt : ∀ x ∈ queL.take qT, x < B.length
  que0 : queL.getD 0 0 = 0
  vis_iff : ∀ k < B.length, (visL.getD k 0 = 1 ↔ k ∈ queL.take qT) ∧
    (visL.getD k 0 = 0 ∨ visL.getD k 0 = 1)
  t_nd : (tBuf.take (qT - 1)).Nodup
  t_mem : ∀ eid ∈ tBuf.take (qT - 1), eid ∈ E ∧ eid < G.m ∧
    ∃ a b, a ∈ queL.take qT ∧ b ∈ queL.take qT ∧ ∃ ha : a < B.length, ∃ hb : b < B.length, a ≠ b ∧
      Joins (G.edges.getD eid (0, 0)) (B[a]'ha) (B[b]'hb)
  reach : ∀ (hB_pos : 0 < B.length) k (hk : k < B.length), visL.getD k 0 = 1 →
    ((branchTreeGraph G (tBuf.take (qT - 1))).induce (B.toFinset : Set ℕ)).Reachable
      ⟨B[0]'hB_pos, List.mem_toFinset.mpr (List.getElem_mem hB_pos)⟩
      ⟨B[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk)⟩
  acyc : ((branchTreeGraph G (tBuf.take (qT - 1))).induce (B.toFinset : Set ℕ)).IsAcyclic
  done_qh : ∀ s < qH,
    ∀ q, localOff G B E (queL.getD s 0) ≤ q → q < localOff G B E (queL.getD s 0 + 1) →
      q < toL.length ∧ visL.getD (toL.getD q 0) 0 = 1

private lemma mem_take_of_lt {l : List ℕ} {i n : ℕ} (h1 : i < n) (h2 : i < l.length) :
    l.getD i 0 ∈ l.take n := by
  have hget : (l.take n)[i]'(by simp; wr_omega) = l[i]'h2 := List.getElem_take
  rw [List.getD_eq_getElem _ _ h2, ← hget]; exact List.getElem_mem _

private lemma bfsSpanInv_push {G : Graph} {B E toL eidL : List ℕ}
    (hB_nd : B.Nodup) (hcsr_s : LocalCSRSound G B E toL eidL)
    {qH qT curV p : ℕ} {vis2 que2 tBuf2 : List ℕ}
    (hinv : BfsSpanInv G B E toL qH qT vis2 que2 tBuf2)
    (hqH_lt : qH < qT) (hcurV_eq : que2.getD qH 0 = curV)
    (hp1 : localOff G B E curV ≤ p) (hp2 : p < localOff G B E (curV + 1))
    (hvn0 : vis2.getD (toL.getD p 0) 0 = 0)
    (hscan : ∀ q, localOff G B E curV ≤ q → q < p → q < toL.length ∧ vis2.getD (toL.getD q 0) 0 = 1) :
    qT < B.length ∧
    BfsSpanInv G B E toL qH (qT + 1)
      (vis2.set (toL.getD p 0) 1) (que2.set qT (toL.getD p 0)) (tBuf2.set (qT - 1) (eidL.getD p 0)) ∧
    (∀ s < qH + 1, (que2.set qT (toL.getD p 0)).getD s 0 = que2.getD s 0) ∧
    (∀ q, localOff G B E curV ≤ q → q < p + 1 →
      q < toL.length ∧ (vis2.set (toL.getD p 0) 1).getD (toL.getD q 0) 0 = 1) := by
  wr_set bLen := B.length
  wr_set nb := toL.getD p 0
  wr_set eidP := eidL.getD p 0
  have hcurV_in_q2 : curV ∈ que2.take qT := by
    rw [← hcurV_eq]; exact mem_take_of_lt hqH_lt (by have := hinv.que_len; have := hinv.qT_le; wr_omega)
  have hcurV_lt : curV < bLen := hinv.que_lt curV hcurV_in_q2
  obtain ⟨hto_len, _, hcsr_sound⟩ := hcsr_s
  obtain ⟨hnb_lt, hnb_ne, heid_E, heid_m, hjoin_p⟩ := hcsr_sound curV hcurV_lt p hp1 hp2
  change nb < bLen at hnb_lt
  change nb ≠ curV at hnb_ne
  change eidP ∈ E at heid_E
  change eidP < G.m at heid_m
  change Joins (G.edges.getD eidP (0, 0)) (B[curV]'hcurV_lt) (B[nb]'hnb_lt) at hjoin_p
  have hp_2e : p < 2 * E.length := lt_of_lt_of_le hp2 (localOff_le_two_mul G B E (by wr_omega))
  have hnb_not : nb ∉ que2.take qT := fun hm => by
    have := (hinv.vis_iff nb hnb_lt).1.mpr hm; wr_omega
  have hqT_lt : qT < bLen := by
    have hsub : (que2.take qT).toFinset ⊂ Finset.range bLen := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx => Finset.mem_range.mpr (hinv.que_lt x (List.mem_toFinset.mp hx)), ?_⟩
      intro heq
      have : nb ∈ (que2.take qT).toFinset := by rw [heq]; exact Finset.mem_range.mpr hnb_lt
      exact hnb_not (List.mem_toFinset.mp this)
    have hcard := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup hinv.que_nd,
      List.length_take_of_le (by have := hinv.que_len; have := hinv.qT_le; wr_omega), Finset.card_range] at hcard
    exact hcard
  wr_set vis3 := vis2.set nb 1
  wr_set que3 := que2.set qT nb
  wr_set tBuf3 := tBuf2.set (qT - 1) eidP
  have hvis_len : vis2.length = bLen := hinv.vis_len
  have hque_len : que2.length = bLen := hinv.que_len
  have htBuf_len : tBuf2.length = bLen := hinv.tBuf_len
  have hqT_pos := hinv.qT_pos
  have hque3_take : que3.take (qT + 1) = que2.take qT ++ [nb] := by
    apply List.ext_getElem (by simp [que3, hque_len]; wr_omega)
    intro i hi _
    simp only [List.getElem_take]
    by_cases hi2 : i < qT
    · rw [List.getElem_append_left (by simp [hque_len]; wr_omega), List.getElem_take, List.getElem_set_ne (by wr_omega)]
    · have hi_eq : i = qT := by simp [que3, hque_len] at hi; wr_omega
      subst i
      rw [List.getElem_append_right (by simp [hque_len]), List.getElem_set_self (by simp [hque_len]; wr_omega)]
      simp [List.length_take_of_le (by wr_omega : qT ≤ que2.length)]
  have htBuf3_take : tBuf3.take qT = tBuf2.take (qT - 1) ++ [eidP] := by
    apply List.ext_getElem (by simp [tBuf3, htBuf_len]; wr_omega)
    intro i hi _
    simp only [List.getElem_take]
    by_cases hi2 : i < qT - 1
    · rw [List.getElem_append_left (by simp [htBuf_len]; wr_omega), List.getElem_take, List.getElem_set_ne (by wr_omega)]
    · have hi_eq : i = qT - 1 := by simp [tBuf3, htBuf_len] at hi; wr_omega
      subst i
      rw [List.getElem_append_right (by simp [htBuf_len]), List.getElem_set_self (by simp [htBuf_len]; wr_omega)]
      simp [List.length_take_of_le (by wr_omega : qT - 1 ≤ tBuf2.length)]
  have heidP_not : eidP ∉ tBuf2.take (qT - 1) := by
    intro hmem
    obtain ⟨_, _, a, b, ha, hb, halt, hblt, _, hje⟩ := hinv.t_mem eidP hmem
    have hnb_eq' : B[nb]'hnb_lt = B[a]'halt ∨ B[nb]'hnb_lt = B[b]'hblt := by
      rcases hjoin_p with ⟨_, h2⟩ | ⟨h1, _⟩ <;> rcases hje with ⟨ja, jb⟩ | ⟨ja, jb⟩
      · right; exact h2.symm.trans jb
      · left; exact h2.symm.trans jb
      · left; exact h1.symm.trans ja
      · right; exact h1.symm.trans ja
    rcases hnb_eq' with heq | heq
    · have hna : nb = a := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨nb, hnb_lt⟩) (a₂ := ⟨a, halt⟩) heq)
      exact hnb_not (hna ▸ ha)
    · have hnb' : nb = b := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨nb, hnb_lt⟩) (a₂ := ⟨b, hblt⟩) heq)
      exact hnb_not (hnb' ▸ hb)
  have hT3_le : (branchTreeGraph G (tBuf2.take (qT - 1))).induce (B.toFinset : Set ℕ) ≤
      (branchTreeGraph G (tBuf3.take qT)).induce (B.toFinset : Set ℕ) := by
    intro x y ⟨hne, eid, heid, hm, hj⟩
    exact ⟨hne, eid, by rw [htBuf3_take]; exact List.mem_append_left _ heid, hm, hj⟩
  have hB_ne : B[curV]'hcurV_lt ≠ B[nb]'hnb_lt := fun heq =>
    hnb_ne.symm (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨curV, hcurV_lt⟩) (a₂ := ⟨nb, hnb_lt⟩) heq))
  have hadj_new : ((branchTreeGraph G (tBuf3.take qT)).induce (B.toFinset : Set ℕ)).Adj
      ⟨B[curV]'hcurV_lt, List.mem_toFinset.mpr (List.getElem_mem hcurV_lt)⟩
      ⟨B[nb]'hnb_lt, List.mem_toFinset.mpr (List.getElem_mem hnb_lt)⟩ :=
    ⟨hB_ne, eidP, by rw [htBuf3_take]; exact List.mem_append_right _ (List.mem_singleton_self _), heid_m, hjoin_p⟩
  have hisol : ∀ z, ¬ ((branchTreeGraph G (tBuf2.take (qT - 1))).induce (B.toFinset : Set ℕ)).Adj
      ⟨B[nb]'hnb_lt, List.mem_toFinset.mpr (List.getElem_mem hnb_lt)⟩ z := by
    intro z ⟨_, eid, heid, _, hj⟩
    obtain ⟨_, _, a, b, ha, hb, halt, hblt, _, hje⟩ := hinv.t_mem eid heid
    have hnb_eq' : B[nb]'hnb_lt = B[a]'halt ∨ B[nb]'hnb_lt = B[b]'hblt := by
      rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hje with ⟨ja, jb⟩ | ⟨ja, jb⟩
      · left; exact h1.symm.trans ja
      · right; exact h1.symm.trans ja
      · right; exact h2.symm.trans jb
      · left; exact h2.symm.trans jb
    rcases hnb_eq' with heq | heq
    · have hna : nb = a := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨nb, hnb_lt⟩) (a₂ := ⟨a, halt⟩) heq)
      exact hnb_not (hna ▸ ha)
    · have hnb' : nb = b := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨nb, hnb_lt⟩) (a₂ := ⟨b, hblt⟩) heq)
      exact hnb_not (hnb' ▸ hb)
  have hacyc3 : ((branchTreeGraph G (tBuf3.take qT)).induce (B.toFinset : Set ℕ)).IsAcyclic := by
    refine trim_isAcyclic_add_pendant hinv.acyc
      (a := ⟨B[curV]'hcurV_lt, List.mem_toFinset.mpr (List.getElem_mem hcurV_lt)⟩)
      (b := ⟨B[nb]'hnb_lt, List.mem_toFinset.mpr (List.getElem_mem hnb_lt)⟩)
      (fun h => hB_ne (congrArg Subtype.val h)) hisol ?_
    intro x y; constructor
    · rintro ⟨hne, eid, heid, hm, hj⟩
      rw [htBuf3_take, List.mem_append, List.mem_singleton] at heid
      rcases heid with hold | rfl
      · exact Or.inl ⟨hne, eid, hold, hm, hj⟩
      · right
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjoin_p with ⟨j1, j2⟩ | ⟨j1, j2⟩
        · exact Or.inl ⟨Subtype.ext (h1.symm.trans j1), Subtype.ext (h2.symm.trans j2)⟩
        · exact Or.inr ⟨Subtype.ext (h1.symm.trans j1), Subtype.ext (h2.symm.trans j2)⟩
        · exact Or.inr ⟨Subtype.ext (h2.symm.trans j2), Subtype.ext (h1.symm.trans j1)⟩
        · exact Or.inl ⟨Subtype.ext (h2.symm.trans j2), Subtype.ext (h1.symm.trans j1)⟩
    · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hT3_le h
      · exact hadj_new
      · exact hadj_new.symm
  refine ⟨hqT_lt, ?_, ?_, ?_⟩
  · refine ⟨hinv.bLen_pos, by wr_omega, by wr_omega, by wr_omega, by simp [vis3, hvis_len, bLen], by simp [que3, hque_len, bLen],
      by simp [tBuf3, htBuf_len, bLen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hque3_take, List.nodup_append]
      exact ⟨hinv.que_nd, List.nodup_singleton _, fun a ha b hb => by simp at hb; subst hb; intro heq; subst heq; exact hnb_not ha⟩
    · intro x hx
      rw [hque3_take, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact hinv.que_lt x h
      · exact hnb_lt
    · rw [List.getD_eq_getElem _ _ (by simp [que3, hque_len]; wr_omega), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
      exact hinv.que0
    · intro k hk
      rw [List.getD_eq_getElem _ _ (by simp [vis3, hvis_len]; wr_omega)]
      by_cases hkn : k = nb
      · subst hkn; rw [List.getElem_set_self (by simp [hvis_len]; exact hnb_lt)]
        exact ⟨⟨fun _ => by rw [hque3_take]; exact List.mem_append_right _ (List.mem_singleton_self _), fun _ => rfl⟩, Or.inr rfl⟩
      · rw [List.getElem_set_ne (by wr_omega), hque3_take]
        have hold := hinv.vis_iff k hk; rw [List.getD_eq_getElem _ _ (by wr_omega)] at hold
        exact ⟨by rw [hold.1, List.mem_append, List.mem_singleton]; exact ⟨Or.inl, fun h => h.resolve_right hkn⟩, hold.2⟩
    · rw [Nat.add_sub_cancel, htBuf3_take, List.nodup_append]
      exact ⟨hinv.t_nd, List.nodup_singleton _, fun a ha b hb => by simp at hb; subst hb; intro heq; subst heq; exact heidP_not ha⟩
    · intro eid heid
      rw [Nat.add_sub_cancel, htBuf3_take, List.mem_append, List.mem_singleton] at heid
      rcases heid with hold | rfl
      · obtain ⟨h1, h2, a, b, ha, hb, halt, hblt, hab, hj⟩ := hinv.t_mem eid hold
        exact ⟨h1, h2, a, b, by rw [hque3_take]; exact List.mem_append_left _ ha,
          by rw [hque3_take]; exact List.mem_append_left _ hb, halt, hblt, hab, hj⟩
      · exact ⟨heid_E, heid_m, curV, nb, by rw [hque3_take]; exact List.mem_append_left _ hcurV_in_q2,
          by rw [hque3_take]; exact List.mem_append_right _ (List.mem_singleton_self _), hcurV_lt, hnb_lt, hnb_ne.symm, hjoin_p⟩
    · intro hBp k hk hvk
      rw [Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ (by simp [vis3, hvis_len]; wr_omega)] at hvk
      by_cases hkn : k = nb
      · subst hkn
        have hreach_curV := hinv.reach hBp curV hcurV_lt ((hinv.vis_iff curV hcurV_lt).1.mpr hcurV_in_q2)
        exact (SimpleGraph.Reachable.mono hT3_le hreach_curV).trans (SimpleGraph.Adj.reachable hadj_new)
      · rw [List.getElem_set_ne (by wr_omega)] at hvk
        exact SimpleGraph.Reachable.mono hT3_le (hinv.reach hBp k hk (by rwa [List.getD_eq_getElem _ _ (by wr_omega)]))
    · rw [Nat.add_sub_cancel]; exact hacyc3
    · intro s hs q hq1 hq2
      have hxs_eq : que3.getD s 0 = que2.getD s 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [que3, hque_len]; wr_omega), List.getElem_set_ne (by wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      obtain ⟨hq, hv1⟩ := hinv.done_qh s hs q (by rwa [← hxs_eq]) (by rwa [← hxs_eq])
      refine ⟨hq, ?_⟩
      have hnb_lt' : toL.getD q 0 < bLen := by
        have hxs_lt : que2.getD s 0 < bLen := hinv.que_lt _ (mem_take_of_lt (by wr_omega) (by wr_omega))
        exact (hcsr_sound (que2.getD s 0) hxs_lt q (by rwa [← hxs_eq]) (by rwa [← hxs_eq])).1
      rw [List.getD_eq_getElem vis3 0 (by simp [vis3, hvis_len]; exact hnb_lt')]
      simp only [vis3]; rw [List.getElem_set]
      by_cases hkn : nb = toL.getD q 0
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]; rwa [List.getD_eq_getElem vis2 0 (by wr_omega)] at hv1
  · intro s hs
    rw [List.getD_eq_getElem _ _ (by simp [que3, hque_len]; wr_omega), List.getElem_set_ne (by wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega)]
  · intro q hq1 hq2
    by_cases hqp : q = p
    · subst hqp
      refine ⟨by wr_omega, ?_⟩
      rw [List.getD_eq_getElem vis3 0 (by simp [vis3, hvis_len]; exact hnb_lt)]
      exact List.getElem_set_self (by simp [hvis_len]; exact hnb_lt)
    · obtain ⟨hq, hv1⟩ := hscan q hq1 (by wr_omega)
      refine ⟨hq, ?_⟩
      have hnb_lt' : toL.getD q 0 < bLen := (hcsr_sound curV hcurV_lt q hq1 (by wr_omega)).1
      rw [List.getD_eq_getElem vis3 0 (by simp [vis3, hvis_len]; exact hnb_lt')]
      simp only [vis3]; rw [List.getElem_set]
      by_cases hkn : nb = toL.getD q 0
      · simp [hkn]
      · simp only [hkn, ↓reduceIte]; rwa [List.getD_eq_getElem vis2 0 (by wr_omega)] at hv1

wram_def bfsSpanScanProg (bLen, toArr, eidArr, vis, que, tOutPtr, p, pEnd, qTail) {
  while p < pEnd {
    nb := mem[toArr + p]
    vn := mem[vis + nb]
    if vn == 0 {
      eid := mem[eidArr + p]
      mem[vis + nb] := 1
      mem[que + qTail] := nb
      tIdx := qTail - 1
      mem[tOutPtr + tIdx] := eid
      qTail := qTail + 1
    } else {
      skip
    }
    p := p + 1
  }
  return qTail
}

/-- Ghost parameter for `bfsSpanScanSpec`: `(G, B, E, toL, eidL, curV, qH, qT0, vis0, que0, tBuf0)`. -/
def bfsSpanScanSpec (w : ℕ) :
    Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, B, E, toL, eidL, curV, qH, qT0, vis0, que0, tBuf0) args =>
    ⨆ (toArr : ℕ) (eidArr : ℕ) (vis : ℕ) (que : ℕ) (tOutPtr : ℕ),
    ⌜args = [B.length, toArr, eidArr, vis, que, tOutPtr,
        localOff G B E curV, localOff G B E (curV + 1), qT0] ∧
      B.Nodup ∧ LocalCSRSound G B E toL eidL ∧
      qH < qT0 ∧ que0.getD qH 0 = curV ∧
      BfsSpanInv G B E toL qH qT0 vis0 que0 tBuf0 ∧
      toArr + 2 * E.length < 2 ^ w ∧ eidArr + 2 * E.length < 2 ^ w ∧
      vis + B.length < 2 ^ w ∧ que + B.length < 2 ^ w ∧ tOutPtr + B.length < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list toArr toL *
    Assn.list eidArr eidL *
    Assn.list vis vis0 *
    Assn.list que que0 *
    Assn.list tOutPtr tBuf0
  post := fun (G, B, E, toL, eidL, curV, qH, qT0, _vis0, que0, _tBuf0) args qT2 =>
    ⨆ (toArr : ℕ) (eidArr : ℕ) (vis : ℕ) (que : ℕ) (tOutPtr : ℕ)
      (vis2 : List ℕ) (que2 : List ℕ) (tBuf2 : List ℕ),
    ⌜args = [B.length, toArr, eidArr, vis, que, tOutPtr,
        localOff G B E curV, localOff G B E (curV + 1), qT0] ∧
      BfsSpanInv G B E toL (qH + 1) qT2 vis2 que2 tBuf2 ∧
      (∀ s < qH + 1, que2.getD s 0 = que0.getD s 0)⌝ *
    Assn.list toArr toL *
    Assn.list eidArr eidL *
    Assn.list vis vis2 *
    Assn.list que que2 *
    Assn.list tOutPtr tBuf2

def bfsSpanScanCost (deg : ℕ) : ℕ := 70 * deg + 20

set_option maxHeartbeats 600000 in
theorem bfsSpanScan_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some bfsSpanScanProg) :
    Meets w prog f ((bfsSpanScanSpec w).withCost fun x _ =>
      bfsSpanScanCost (localDeg x.1 x.2.1 x.2.2.1 x.2.2.1.length x.2.2.2.2.2.1)) := by
  sep_enter ⟨G, B, E, toL, eidL, curV, qH, qT0, vis0, que0, tBuf0⟩
    with hB_nd hcsr_s hqH_lt hcurV_eq hinv0 htoW heidW hvisW hqueW htOutW hblW helW
  have hcurV_lt : curV < B.length := by
    have := hinv0.que_len; have := hinv0.qT_le
    exact hinv0.que_lt curV (by rw [← hcurV_eq]; exact mem_take_of_lt hqH_lt (by wr_omega))
  have hdiff : localOff G B E (curV + 1) - localOff G B E curV = localDeg G B E E.length curV := by
    rw [localOff_succ]; wr_omega
  obtain ⟨hto_len, heid_len, hcsr_sound⟩ := hcsr_s
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let p := st.1; let qT := st.2.1; let nb_ := st.2.2.1; let vn_ := st.2.2.2.1
      let eid_ := st.2.2.2.2.1; let tIdx_ := st.2.2.2.2.2.1
      let visL := st.2.2.2.2.2.2.1; let queL := st.2.2.2.2.2.2.2.1; let tBuf := st.2.2.2.2.2.2.2.2
      ⟨[B.length, toArr, eidArr, vis, que, tOutPtr, p, localOff G B E (curV + 1), qT,
        nb_, vn_, eid_, tIdx_],
       localOff G B E curV ≤ p ∧ p ≤ localOff G B E (curV + 1) ∧
         qH < qT ∧
         BfsSpanInv G B E toL qH qT visL queL tBuf ∧
         (∀ s < qH + 1, queL.getD s 0 = que0.getD s 0) ∧
         (∀ q, localOff G B E curV ≤ q → q < p → q < toL.length ∧ visL.getD (toL.getD q 0) 0 = 1),
       70 * (localOff G B E (curV + 1) - p) + 12,
       [Assn.list toArr toL, Assn.list eidArr eidL,
        Assn.list vis visL, Assn.list que queL, Assn.list tOutPtr tBuf]⟩)
    (fun st => localOff G B E (curV + 1) - st.1)
    from (localOff G B E curV, qT0, 0, 0, 0, 0, vis0, que0, tBuf0)
    with ⟨p, qT, nb_, vn_, eid_, tIdx_, visL, queL, tBuf⟩
  · have hp_lt : p < localOff G B E (curV + 1) := by wr_omega
    have hp_2e : p < 2 * E.length := lt_of_lt_of_le hp_lt (localOff_le_two_mul G B E (by wr_omega))
    obtain ⟨hnb_lt, _, _, _, _⟩ := hcsr_sound curV hcurV_lt p (by wr_omega) hp_lt
    wr_set nb := toL.getD p 0
    have hnb_get : toL[p]'(by wr_omega) = nb := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvis_len := hinv_3.vis_len
    have hque_len := hinv_3.que_len
    have htBuf_len := hinv_3.tBuf_len
    have hqT_pos := hinv_3.qT_pos
    have hqT_le := hinv_3.qT_le
    have hnb_vis : toL[p]'(by wr_omega) < visL.length := by rw [hnb_get]; wr_omega
    sep_step -- nb := mem[toArr + p]
    sep_step -- vn := mem[vis + nb]
    have hvn_get : vn = visL.getD nb 0 := by
      rw [hvn]; convert (List.getD_eq_getElem visL 0 (by wr_omega)).symm using 2; exact hnb_get.symm
    sep_step -- if vn == 0
    · have hvn0 : visL.getD nb 0 = 0 := by wr_omega
      have hcurV_eq' : queL.getD qH 0 = curV := by rw [hinv_4 qH (by wr_omega), hcurV_eq]
      obtain ⟨hqT_lt, hinv_next, hque_pres, hscan_next⟩ :=
        bfsSpanInv_push hB_nd ⟨hto_len, heid_len, hcsr_sound⟩ hinv_3 hinv_2 hcurV_eq' (by wr_omega) hp_lt hvn0 hinv_5
      have hqT_q : qT < queL.length := by wr_omega
      have hqTm1_t : qT - 1 < tBuf.length := by wr_omega
      sep_step; sep_step -- eid := mem[eidArr + p]
      sep_step; sep_step -- mem[vis + nb] := 1
      sep_step; sep_step -- mem[que + qTail] := nb
      sep_step; sep_step -- tIdx := qTail - 1
      sep_step; sep_step -- mem[tOutPtr + tIdx] := eid
      sep_step -- qTail := qTail + 1
      sep_step -- p := p + 1
      · have heid_get : eidL[p]'(by wr_omega) = eidL.getD p 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
        rw [hnb_get, heid_get]; exact hinv_next
      · intro s hs; rw [hnb_get, hque_pres s hs, hinv_4 s hs]
      · rw [hnb_get]; exact hscan_next
    · sep_step -- skip
      sep_step -- p := p + 1
      intro q hq1 hq2
      by_cases hqp : q = p
      · subst hqp
        have hvis_nb : visL.getD nb 0 = 1 := by
          rcases (hinv_3.vis_iff nb hnb_lt).2 with h0 | h1; wr_omega; exact h1
        exact ⟨by wr_omega, hvis_nb⟩
      · exact hinv_5 q hq1 (by wr_omega)
  · have hpeq : p = localOff G B E (curV + 1) := by wr_omega
    subst hpeq
    have hinv_end : BfsSpanInv G B E toL (qH + 1) qT visL queL tBuf :=
      { hinv_3 with
        qH_le := by wr_omega
        done_qh := fun s hs q hq1 hq2 => by
          by_cases hsq : s = qH
          · subst s
            have hcur_eq : queL.getD qH 0 = curV := by rw [hinv_4 qH (by wr_omega), hcurV_eq]
            exact hinv_5 q (by rwa [← hcur_eq]) (by rwa [← hcur_eq])
          · exact hinv_3.done_qh s (by wr_omega) q hq1 hq2 }
    sep_step -- return qTail
  · unfold bfsSpanScanCost; rw [localOff_succ]; push_cast; wr_omega
  · rw [localOff_succ]; wr_omega

wram_def bfsSpanningTreeProg (fillP scanP : ℕ) (bLen, off, toArr, eidArr, vis, que, tOutPtr) {
  x := fillP(vis, bLen, 0)
  mem[vis] := 1
  mem[que] := 0
  qHead := 0
  qTail := 1
  while qHead < qTail {
    curV := mem[que + qHead]
    qHead := qHead + 1
    p := mem[off + curV]
    pEnd := mem[off + curV + 1]
    qTail := scanP(bLen, toArr, eidArr, vis, que, tOutPtr, p, pEnd, qTail)
    skip
  }
  tLen := qTail - 1
  return tLen
}

def bfsSpanningTreeSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, B, E, offArr, toL, eidL) args => ⨆ (off : ℕ) (toArr : ℕ) (eidArr : ℕ) (vis : ℕ) (que : ℕ) (tOutPtr : ℕ),
    ⌜args = [B.length, off, toArr, eidArr, vis, que, tOutPtr] ∧
      B.Nodup ∧ 0 < B.length ∧
      ((branchTreeGraph G E).induce (B.toFinset : Set ℕ)).Connected ∧
      offArr.length = B.length + 1 ∧ (∀ x ≤ B.length, offArr.getD x 0 = localOff G B E x) ∧
      LocalCSRSound G B E toL eidL ∧
      (∀ eid ∈ E, ∀ x (hx : x < B.length), ∀ y (hy : y < B.length), x ≠ y →
        Joins (G.edges.getD eid (0, 0)) (B[x]'hx) (B[y]'hy) →
        ∃ p, localOff G B E x ≤ p ∧ p < localOff G B E (x + 1) ∧
          ∃ hp : p < toL.length, toL[p]'hp = y) ∧
      off + (B.length + 1) < 2 ^ w ∧ toArr + 2 * E.length < 2 ^ w ∧ eidArr + 2 * E.length < 2 ^ w ∧
      vis + B.length < 2 ^ w ∧ que + B.length < 2 ^ w ∧ tOutPtr + B.length < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list off offArr *
    Assn.list toArr toL *
    Assn.list eidArr eidL *
    Assn.block vis B.length *
    Assn.block que B.length *
    Assn.block tOutPtr B.length
  post := fun (G, B, E, offArr, toL, eidL) args tLen => ⨆ (off : ℕ) (toArr : ℕ) (eidArr : ℕ) (vis : ℕ) (que : ℕ) (tOutPtr : ℕ)
      (T : List ℕ),
    ⌜args = [B.length, off, toArr, eidArr, vis, que, tOutPtr] ∧
      tLen = T.length ∧ T.length = B.length - 1 ∧
      T.Nodup ∧ (∀ eid ∈ T, eid ∈ E) ∧
      (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B.toFinset ∧ (G.edges.getD eid (0, 0)).2 ∈ B.toFinset) ∧
      ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).IsTree⌝ *
    Assn.list off offArr *
    Assn.list toArr toL *
    Assn.list eidArr eidL *
    Assn.block vis B.length *
    Assn.block que B.length *
    Assn.list tOutPtr T *
    Assn.block (tOutPtr + T.length) (B.length - T.length)

def bfsSpanningTreeCost (bLen eLen : ℕ) : ℕ := 130 * bLen + 150 * eLen + 120

set_option maxHeartbeats 600000 in
theorem bfsSpanningTree_meets {w : ℕ} {prog : Program} {f fillP scanP : ℕ}
    (hp : prog.procs[f]? = some (bfsSpanningTreeProg fillP scanP))
    (hfill : Meets w prog fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hscan : Meets w prog scanP ((bfsSpanScanSpec w).withCost fun x _ =>
      bfsSpanScanCost (localDeg x.1 x.2.1 x.2.2.1 x.2.2.1.length x.2.2.2.2.2.1))) :
    Meets w prog f ((bfsSpanningTreeSpec w).withCost fun x _ => bfsSpanningTreeCost x.2.1.length x.2.2.1.length) := by
  sep_enter ⟨G, B, E, offArr, toL, eidL⟩ with hB_nd hB_pos hConn hoff_len hoff_get hcsr_s hcsr_c hoffW htoW heidW hvisW hqueW htOutW hblW helW
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set bLen := B.length
  wr_set eLen := E.length
  refine se_unpack_block (pre := [Assn.list off offArr, Assn.list toArr toL, Assn.list eidArr eidL])
    (post := [Assn.block que bLen, Assn.block tOutPtr bLen]) fun vis0 hvis0 => ?_
  refine se_unpack_block (pre := [Assn.list off offArr, Assn.list toArr toL, Assn.list eidArr eidL, Assn.list vis vis0])
    (post := [Assn.block tOutPtr bLen]) fun que0 hque0 => ?_
  refine se_unpack_block (pre := [Assn.list off offArr, Assn.list toArr toL, Assn.list eidArr eidL,
    Assn.list vis vis0, Assn.list que que0])
    (post := []) fun tOut0 htOut0 => ?_
  sep_step from (vis0, 0) -- fillP(vis, bLen, 0)
  sep_step -- mem[vis] := 1
  sep_step -- mem[que] := 0
  sep_step -- qHead := 0
  sep_step -- qTail := 1
  wr_set visInit := (List.replicate vis0.length 0).set 0 1
  wr_set queInit := que0.set 0 0
  have hvisInit_len : visInit.length = bLen := by simp [visInit, hvis0]
  have hqueInit_len : queInit.length = bLen := by simp [queInit, hque0]
  have hinv_init : BfsSpanInv G B E toL 0 1 visInit queInit tOut0 := by
    have hqt1 : queInit.take 1 = [0] := by
      cases h : que0 with | nil => rw [h] at hque0; simp at hque0; wr_omega | cons _ _ => simp [queInit, h]
    refine ⟨hB_pos, by wr_omega, by wr_omega, by wr_omega, hvisInit_len, hqueInit_len, htOut0,
      by rw [hqt1]; exact List.nodup_singleton 0,
      fun x hx => by rw [hqt1, List.mem_singleton] at hx; subst hx; exact hB_pos,
      by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_set_self (by simp [hque0]; wr_omega),
      fun k hk => by
        rw [hqt1, List.mem_singleton, List.getD_eq_getElem _ _ (by wr_omega)]
        by_cases hk0 : k = 0
        · subst hk0; rw [List.getElem_set_self (by simp [hvis0]; wr_omega)]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, Or.inr rfl⟩
        · rw [List.getElem_set_ne (by wr_omega), List.getElem_replicate]; exact ⟨⟨fun h => by wr_omega, fun h => absurd h hk0⟩, Or.inl rfl⟩,
      by simp,
      fun _ h => by simp at h,
      fun _ k hk hvk => by
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hvk
        by_cases hk0 : k = 0
        · subst hk0; exact SimpleGraph.Reachable.refl _
        · rw [List.getElem_set_ne (by wr_omega), List.getElem_replicate] at hvk; wr_omega,
      fun v p hp => by exfalso; cases p with | nil => exact hp.ne_nil rfl | cons h _ => exact absurd h.2 (by simp),
      fun s hs => by wr_omega⟩
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let qH := st.1; let qT := st.2.1; let curV_ := st.2.2.1; let p_ := st.2.2.2.1
      let pEnd_ := st.2.2.2.2.1; let visL := st.2.2.2.2.2.1
      let queL := st.2.2.2.2.2.2.1; let tBuf := st.2.2.2.2.2.2.2
      ⟨[bLen, off, toArr, eidArr, vis, que, tOutPtr, 0, qH, qT, curV_, p_, pEnd_, 0],
       BfsSpanInv G B E toL qH qT visL queL tBuf,
       100 * (bLen - qH) +
         70 * (2 * eLen - ((List.range qH).map fun s => localDeg G B E eLen (queL.getD s 0)).sum) + 30,
       [Assn.list off offArr, Assn.list toArr toL, Assn.list eidArr eidL,
        Assn.list vis visL, Assn.list que queL, Assn.list tOutPtr tBuf]⟩)
    (fun st => bLen - st.1)
    from (0, 1, 0, 0, 0, visInit, queInit, tOut0)
    with ⟨qH, qT, curV_, p_, pEnd_, visL, queL, tBuf⟩
  · have hqH_lt : qH < qT := by wr_omega
    have hque_len := hinv.que_len
    have hqT_le := hinv.qT_le
    have hcurV_mem : queL.getD qH 0 ∈ queL.take qT := mem_take_of_lt hqH_lt (by wr_omega)
    have hcurV_lt : queL.getD qH 0 < bLen := hinv.que_lt _ hcurV_mem
    wr_set curV := queL.getD qH 0
    have hcurV_get : queL[qH]'(by wr_omega) = curV := (List.getD_eq_getElem queL 0 (by wr_omega)).symm
    have hoff1 : offArr[curV]'(by wr_omega) = localOff G B E curV := by
      have := hoff_get curV (by wr_omega); rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hoff2 : offArr[curV + 1]'(by wr_omega) = localOff G B E (curV + 1) := by
      have := hoff_get (curV + 1) (by wr_omega); rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hsum_deg_next : ((List.range (qH + 1)).map fun s => localDeg G B E eLen (queL.getD s 0)).sum =
        ((List.range qH).map fun s => localDeg G B E eLen (queL.getD s 0)).sum +
        localDeg G B E eLen curV := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hsum_deg_le : ((List.range (qH + 1)).map fun s => localDeg G B E eLen (queL.getD s 0)).sum ≤ 2 * eLen := by
      have htake_eq : queL.take (qH + 1) = (List.range (qH + 1)).map fun s => queL.getD s 0 := by
        apply List.ext_getElem (by simp [hque_len]; wr_omega); intro s hs _
        have hs' : s < qH + 1 := by simp at hs; wr_omega
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem queL 0 (by wr_omega)).symm
      have hnodup_qh : ((List.range (qH + 1)).map fun s => queL.getD s 0).Nodup := by
        rw [← htake_eq]
        exact hinv.que_nd.sublist (List.take_sublist_take_left (by wr_omega))
      have hsub : ((List.range (qH + 1)).map fun s => queL.getD s 0).toFinset ⊆ Finset.range bLen := by
        intro x hx
        rw [← htake_eq, List.mem_toFinset] at hx
        exact Finset.mem_range.mpr (hinv.que_lt _ (List.take_sublist_take_left (by wr_omega) |>.subset hx))
      have h1 : ((List.range (qH + 1)).map fun s => localDeg G B E eLen (queL.getD s 0)).sum =
          ∑ x ∈ ((List.range (qH + 1)).map fun s => queL.getD s 0).toFinset, localDeg G B E eLen x := by
        rw [List.sum_toFinset _ hnodup_qh, List.map_map]; rfl
      have h2 : ∑ x ∈ Finset.range bLen, localDeg G B E eLen x = ((List.range bLen).map (localDeg G B E eLen)).sum := by
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rw [h1]
      exact le_trans (Finset.sum_le_sum_of_subset hsub) (by rw [h2]; exact (sum_localDeg_le G B E eLen).trans (by wr_omega))
    have hoff1' : offArr[queL[qH]'(by wr_omega)]'(by rw [hcurV_get]; wr_omega) = localOff G B E curV := by
      convert hoff1 using 2
    have hoff2' : offArr[queL[qH]'(by wr_omega) + 1]'(by rw [hcurV_get]; wr_omega) = localOff G B E (curV + 1) := by
      convert hoff2 using 2; wr_omega
    sep_step -- curV := mem[que + qHead]
    sep_step -- qHead := qHead + 1
    sep_step -- p := mem[off + curV]
    sep_step -- pEnd := mem[off + curV + 1]
    sep_step from (G, B, E, toL, eidL, curV, qH, qT, visL, queL, tBuf) -- qTail := scanP(...)
    sep_step -- skip
    have hsum_eq : ((List.range (qH + 1)).map fun s => localDeg G B E eLen (que2.getD s 0)).sum =
        ((List.range (qH + 1)).map fun s => localDeg G B E eLen (queL.getD s 0)).sum := by
      congr 1; apply List.map_congr_left; intro s hs
      rw [‹∀ s < qH + 1, que2.getD s 0 = queL.getD s 0› s (List.mem_range.mp hs)]
    unfold bfsSpanScanCost; dsimp only [eLen] at hsum_eq hsum_deg_next hsum_deg_le ⊢
    rw [hsum_eq, hsum_deg_next]; push_cast; wr_omega
  · have hqH_le_qT := hinv.qH_le
    have hqHT : qH = qT := by wr_omega
    subst qT
    wr_set T := tBuf.take (qH - 1)
    have hque_len := hinv.que_len
    have hvis_len := hinv.vis_len
    have htBuf_len := hinv.tBuf_len
    have hqH_pos := hinv.qT_pos
    have hqH_le := hinv.qT_le
    have hall_vis : ∀ k < bLen, visL.getD k 0 = 1 := by
      intro k hk
      obtain ⟨wk⟩ := hConn.preconnected
        ⟨B[0]'hB_pos, List.mem_toFinset.mpr (List.getElem_mem hB_pos)⟩
        ⟨B[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk)⟩
      have hwalk_vis : ∀ {x y : (B.toFinset : Set ℕ)}
          (w0 : ((branchTreeGraph G E).induce (B.toFinset : Set ℕ)).Walk x y),
          (∀ kx (hkx : kx < bLen), B[kx]'hkx = x.1 → visL.getD kx 0 = 1) →
          (∀ ky (hky : ky < bLen), B[ky]'hky = y.1 → visL.getD ky 0 = 1) := by
        intro x y w0; induction w0 with
        | nil => exact id
        | cons hxy w' ih =>
          rename_i u0 v0 w1
          intro hu0
          apply ih
          intro kv hkv hbv
          obtain ⟨ku, hku, hbu⟩ := List.getElem_of_mem (List.mem_toFinset.mp u0.2)
          have hvis_u : visL.getD ku 0 = 1 := hu0 ku hku hbu
          have hku_in : ku ∈ queL.take qH := (hinv.vis_iff ku hku).1.mp hvis_u
          obtain ⟨s, hs, hqs⟩ := List.getElem_of_mem hku_in
          have hs_lt : s < qH := by rw [List.length_take_of_le (by wr_omega)] at hs; exact hs
          have hqs_eq : queL.getD s 0 = ku := by
            rw [List.getD_eq_getElem _ _ (by wr_omega)]
            have ht : (queL.take qH)[s]'hs = queL[s]'(by wr_omega) := List.getElem_take
            exact ht.symm.trans hqs
          obtain ⟨hne, eid, heid, _, hj⟩ := hxy
          have hne_uv : ku ≠ kv := fun heq => hne (by subst heq; exact hbu.symm.trans hbv)
          have hj' : Joins (G.edges.getD eid (0, 0)) (B[ku]'hku) (B[kv]'hkv) := by rwa [hbu, hbv]
          obtain ⟨p, hp1, hp2, hplen, htp⟩ := hcsr_c eid heid ku hku kv hkv hne_uv hj'
          obtain ⟨_, hv1⟩ := hinv.done_qh s hs_lt p (by rwa [hqs_eq]) (by rwa [hqs_eq])
          rwa [List.getD_eq_getElem _ _ hplen, htp] at hv1
      refine hwalk_vis wk (fun k0 hk0 hb0 => ?_) k hk rfl
      have hk0_eq : k0 = 0 := congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp hB_nd) (a₁ := ⟨k0, hk0⟩) (a₂ := ⟨0, hB_pos⟩) hb0)
      subst hk0_eq
      exact (hinv.vis_iff 0 hB_pos).1.mpr (by rw [← hinv.que0]; exact mem_take_of_lt (by wr_omega) (by wr_omega))
    have hqH_eq : qH = bLen := by
      have hsub : Finset.range bLen ⊆ (queL.take qH).toFinset := fun k hk =>
        List.mem_toFinset.mpr ((hinv.vis_iff k (Finset.mem_range.mp hk)).1.mp (hall_vis k (Finset.mem_range.mp hk)))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range, List.toFinset_card_of_nodup hinv.que_nd, List.length_take_of_le (by wr_omega)] at hcard
      wr_omega
    have hT_len : T.length = bLen - 1 := by
      simp only [T, List.length_take, htBuf_len, hqH_eq]; wr_omega
    have hT_nd : T.Nodup := hinv.t_nd
    have hT_tree : ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).IsTree :=
      branchTreeGraph_isTree_of_reach_acyclic hB_pos (fun k hk => hinv.reach hB_pos k hk (hall_vis k hk)) hinv.acyc
    have hsum_deg_end : ((List.range qH).map fun s => localDeg G B E eLen (queL.getD s 0)).sum ≤ 2 * eLen := by
      have htake_eq : queL.take qH = (List.range qH).map fun s => queL.getD s 0 := by
        apply List.ext_getElem (by simp [hque_len]; wr_omega); intro s hs _
        have hs' : s < qH := by simp [hque_len] at hs; wr_omega
        simp only [List.getElem_take, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem queL 0 (by wr_omega)).symm
      have hnodup_qh : ((List.range qH).map fun s => queL.getD s 0).Nodup := by rw [← htake_eq]; exact hinv.que_nd
      have hsub : ((List.range qH).map fun s => queL.getD s 0).toFinset ⊆ Finset.range bLen := by
        intro x hx; rw [← htake_eq, List.mem_toFinset] at hx; exact Finset.mem_range.mpr (hinv.que_lt x hx)
      have h1 : ((List.range qH).map fun s => localDeg G B E eLen (queL.getD s 0)).sum =
          ∑ x ∈ ((List.range qH).map fun s => queL.getD s 0).toFinset, localDeg G B E eLen x := by
        rw [List.sum_toFinset _ hnodup_qh, List.map_map]; rfl
      have h2 : ∑ x ∈ Finset.range bLen, localDeg G B E eLen x = ((List.range bLen).map (localDeg G B E eLen)).sum := by
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rw [h1]
      exact le_trans (Finset.sum_le_sum_of_subset hsub) (by rw [h2]; exact (sum_localDeg_le G B E eLen).trans (by wr_omega))
    sep_step -- tLen := qTail - 1
    sep_apply (Assn.list_le_block hvis_len)
    sep_apply (Assn.list_le_block hque_len)
    sep_apply (show Assn.list tOutPtr tBuf ≤ Assn.list tOutPtr T * Assn.block (tOutPtr + T.length) (bLen - T.length) by
      have htsp : tBuf = T ++ tBuf.drop (qH - 1) := (List.take_append_drop (qH - 1) tBuf).symm
      rw [htsp, Assn.list_append]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [T, htBuf_len]; wr_omega)))
    have hT_end : ∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B.toFinset ∧ (G.edges.getD eid (0, 0)).2 ∈ B.toFinset := by
      intro eid heid
      obtain ⟨_, hm, a, b, _, _, halt, hblt, _, hj⟩ := hinv.t_mem eid heid
      refine ⟨hm, ?_, ?_⟩
      · rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact List.mem_toFinset.mpr (List.getElem_mem halt)
        · rw [h1]; exact List.mem_toFinset.mpr (List.getElem_mem hblt)
      · rcases hj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact List.mem_toFinset.mpr (List.getElem_mem hblt)
        · rw [h2]; exact List.mem_toFinset.mpr (List.getElem_mem halt)
    have hT_E : ∀ eid ∈ T, eid ∈ E := fun eid heid => (hinv.t_mem eid heid).1
    sep_step -- return tLen
  · unfold bfsSpanningTreeCost; simp [hvis0]; wr_omega

/-! ## Section 5: `trimBranchTreeProg`, `trimBranchTree_meets`, and `trimTreeMod` -/

/-- Scratch size needed by `trimBranchTreeProg bLen eLen`:
`deg` (`bLen`) + `off` (`bLen + 1`) + `cur` (`bLen`) + `vis` (`bLen`) + `que` (`bLen`)
+ `to` (`2 * eLen`) + `eidArr` (`2 * eLen`). -/
def trimBranchTreeScratch (bLen eLen : ℕ) : ℕ :=
  5 * bLen + 1 + 2 * eLen + 2 * eLen

private lemma trimBranchTreeScratch_split (bLen eLen scratch : ℕ) :
    Assn.block scratch (trimBranchTreeScratch bLen eLen) =
      Assn.block scratch bLen *
      Assn.block (scratch + bLen) (bLen + 1) *
      Assn.block (scratch + bLen + bLen + 1) bLen *
      Assn.block (scratch + bLen + bLen + 1 + bLen) bLen *
      Assn.block (scratch + bLen + bLen + 1 + bLen + bLen) bLen *
      Assn.block (scratch + bLen + bLen + 1 + bLen + bLen + bLen) (2 * eLen) *
      Assn.block (scratch + bLen + bLen + 1 + bLen + bLen + bLen + 2 * eLen) (2 * eLen) := by
  unfold trimBranchTreeScratch
  rw [show 5 * bLen + 1 + 2 * eLen + 2 * eLen =
      bLen + (bLen + 1) + bLen + bLen + bLen + 2 * eLen + 2 * eLen by wr_omega]
  rw [Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [Nat.add_assoc]

wram_def trimBranchTreeProg (markP clearP degP prefP scatP bfsP : ℕ)
    (gPtr, bLen, bPtr, eLen, ePtr, vIdxPtr, tOutPtr, scratch) {
  n := mem[gPtr]
  deg := scratch
  off := deg + bLen
  cur := off + bLen + 1
  vis := cur + bLen
  que := vis + bLen
  toArr := que + bLen
  eidArr := toArr + eLen + eLen
  x := markP(bLen, bPtr, vIdxPtr)
  x := degP(gPtr, bLen, eLen, ePtr, vIdxPtr, deg)
  x := prefP(bLen, deg, off, cur)
  x := scatP(gPtr, bLen, eLen, ePtr, vIdxPtr, cur, toArr, eidArr)
  tLen := bfsP(bLen, off, toArr, eidArr, vis, que, tOutPtr)
  x := clearP(n, bLen, bPtr, vIdxPtr)
  return tLen
}

/-- Specification of `trimBranchTreeProg`: emits a spanning tree `T` of `(B, E)` in `tOutPtr`
while leaving `G.encode`, `B`, `E`, and the zeroed `vIdx` array intact! -/
def trimBranchTreeSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, B, E) args => ⨆ (gPtr : ℕ) (bPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (tOutPtr : ℕ) (scratch : ℕ),
    ⌜args = [gPtr, B.length, bPtr, E.length, ePtr, vIdxPtr, tOutPtr, scratch] ∧
      G.IsValid ∧ B.Nodup ∧ 0 < B.length ∧ (∀ v ∈ B, v < G.n) ∧
      (∀ eid ∈ E, eid < G.m) ∧
      ((branchTreeGraph G E).induce (B.toFinset : Set ℕ)).Connected ∧
      gPtr + G.encode.length < 2 ^ w ∧
      bPtr + B.length < 2 ^ w ∧
      ePtr + E.length < 2 ^ w ∧
      vIdxPtr + G.n < 2 ^ w ∧
      tOutPtr + B.length < 2 ^ w ∧
      scratch + trimBranchTreeScratch B.length E.length < 2 ^ w ∧
      G.n + 2 < 2 ^ w ∧ G.m * 2 + 4 < 2 ^ w ∧
      B.length + 2 < 2 ^ w ∧ 2 * E.length + 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode *
    Assn.list bPtr B *
    Assn.list ePtr E *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.block tOutPtr B.length *
    Assn.block scratch (trimBranchTreeScratch B.length E.length)
  post := fun (G, B, E) args tLen => ⨆ (gPtr : ℕ) (bPtr : ℕ) (ePtr : ℕ) (vIdxPtr : ℕ) (tOutPtr : ℕ) (scratch : ℕ)
      (T : List ℕ),
    ⌜args = [gPtr, B.length, bPtr, E.length, ePtr, vIdxPtr, tOutPtr, scratch] ∧
      tLen = T.length ∧ T.length = B.length - 1 ∧
      T.Nodup ∧ (∀ eid ∈ T, eid ∈ E) ∧
      (∀ eid ∈ T, eid < G.m ∧ (G.edges.getD eid (0, 0)).1 ∈ B.toFinset ∧ (G.edges.getD eid (0, 0)).2 ∈ B.toFinset) ∧
      ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).IsTree⌝ *
    Assn.list gPtr G.encode *
    Assn.list bPtr B *
    Assn.list ePtr E *
    Assn.list vIdxPtr (List.replicate G.n G.n) *
    Assn.list tOutPtr T *
    Assn.block (tOutPtr + T.length) (B.length - T.length) *
    Assn.block scratch (trimBranchTreeScratch B.length E.length)

def trimBranchTreeCost (bLen eLen : ℕ) : ℕ :=
  380 * bLen + 480 * eLen + 400

set_option maxHeartbeats 800000 in
theorem trimBranchTree_meets {w : ℕ} {prog : Program} {f markP clearP degP prefP scatP bfsP : ℕ}
    (hp : prog.procs[f]? = some (trimBranchTreeProg markP clearP degP prefP scatP bfsP))
    (hmark : Meets w prog markP ((markVIdxSpec w).withCost fun x _ => markVIdxCost x.2.length))
    (hclear : Meets w prog clearP ((clearVIdxSpec w).withCost fun x _ => clearVIdxCost x.2.length))
    (hdeg : Meets w prog degP ((countLocalDegSpec w).withCost fun x _ => countLocalDegCost x.2.1.length x.2.2.length))
    (hpref : Meets w prog prefP ((prefixSumLocalOffSpec w).withCost fun x _ => prefixSumLocalOffCost x.2.1.length))
    (hscat : Meets w prog scatP ((scatterLocalCSRSpec w).withCost fun x _ => scatterLocalCSRCost x.2.2.1.length))
    (hbfs : Meets w prog bfsP ((bfsSpanningTreeSpec w).withCost fun x _ => bfsSpanningTreeCost x.2.1.length x.2.2.1.length)) :
    Meets w prog f ((trimBranchTreeSpec w).withCost fun x _ => trimBranchTreeCost x.2.1.length x.2.2.length) := by
  sep_enter ⟨G, B, E⟩ with hG hB_nd hB_pos hB_lt hE_lt hConn hgW hbW heW hvIdxW htOutW hscrW hnW hmW hblW helW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hgn_len : G.encode.length = 2 + 2 * G.m := graph_encode_len_trim G
  have hscrW' : scratch + (5 * B.length + 1 + 2 * E.length + 2 * E.length) < 2 ^ w := hscrW
  sep_apply (trimBranchTreeScratch_split B.length E.length scratch)
  sep_step -- n := mem[gPtr]
  have hn_eq : n = G.n := hn
  subst hn_eq
  sep_step -- deg
  sep_step -- off
  sep_step -- cur
  sep_step -- vis
  sep_step -- que
  sep_step -- toArr
  sep_step -- eidArr
  sep_step from (G.n, B) -- markP
  sep_step from (G, B, E) -- degP
  sep_step from (G, B, E) -- prefP
  sep_step from (G, B, E, curArr) -- scatP
  sep_step from (G, B, E, offArr, toL, eidL) -- bfsP
  sep_step from (G.n, B) -- clearP
  sep_apply (show Assn.list scratch (localDegList G B E E.length) *
      Assn.list (scratch + B.length) offArr *
      Assn.block (scratch + B.length + B.length + 1) B.length *
      Assn.block (scratch + B.length + B.length + 1 + B.length) B.length *
      Assn.block (scratch + B.length + B.length + 1 + B.length + B.length) B.length *
      Assn.list (scratch + B.length + B.length + 1 + B.length + B.length + B.length) toL *
      Assn.list (scratch + B.length + B.length + 1 + B.length + B.length + B.length + 2 * E.length) eidL ≤
      Assn.block scratch (trimBranchTreeScratch B.length E.length) by
    rw [trimBranchTreeScratch_split]
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block (localDegList_length G B E E.length))
        (Assn.list_le_block ‹offArr.length = B.length + 1›))
        le_rfl) le_rfl) le_rfl)
      (Assn.list_le_block ‹LocalCSRSound G B E toL eidL›.1))
      (Assn.list_le_block ‹LocalCSRSound G B E toL eidL›.2.1))
  sep_step -- return tLen
  · unfold trimBranchTreeCost markVIdxCost clearVIdxCost countLocalDegCost
      prefixSumLocalOffCost scatterLocalCSRCost bfsSpanningTreeCost
    push_cast; wr_omega

/-- Deterministic linkable module containing `rm_trimBranchTree` and its CSR/BFS helpers. -/
def trimTreeMod : Module String := ⟨[
  ("rm_markVIdx", fun _ => markVIdxProg),
  ("rm_clearVIdx", fun _ => clearVIdxProg),
  ("rm_countLocalDeg", fun idx => countLocalDegProg (idx "fill")),
  ("rm_prefixSumLocalOff", fun _ => prefixSumLocalOffProg),
  ("rm_scatterLocalCSR", fun _ => scatterLocalCSRProg),
  ("rm_bfsSpanScan", fun _ => bfsSpanScanProg),
  ("rm_bfsSpanningTree", fun idx => bfsSpanningTreeProg (idx "fill") (idx "rm_bfsSpanScan")),
  ("rm_trimBranchTree", fun idx => trimBranchTreeProg (idx "rm_markVIdx") (idx "rm_clearVIdx")
    (idx "rm_countLocalDeg") (idx "rm_prefixSumLocalOff") (idx "rm_scatterLocalCSR")
    (idx "rm_bfsSpanningTree"))
]⟩

theorem trimTreeMod_noRand : trimTreeMod.NoRand := by
  unfold trimTreeMod; wram_no_rand

end MinorDecomp
