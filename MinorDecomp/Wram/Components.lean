module

public import MinorDecomp.Wram.Incidence
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# Connected components

This file implements and verifies linear-time connected-component labeling of a valid graph `G`
given in adjacency/incidence arrays (`MinorDecomp/Wram/Incidence.lean`).

Given `Assn.adj o nb G.n (incNbrList G)`, `components` allocates `2 * G.n` cells from the tank at
`h` (component labels `L` at `h` and a shared BFS queue at `h + G.n`), scans vertices
`s = 0, …, G.n - 1`, runs BFS from each unvisited vertex to label its component with `c`, and
returns the number of components `c`.

The specification `IsCompLabels G c L` states:
* `L.length = G.n` and every vertex label is `< c`;
* `L.getD u 0 = L.getD v 0 ↔ G.adj.Reachable u v` for all `u, v < G.n`;
* the labels `0, …, c - 1` appear in the order of the first vertex of each component.

Total running time is `O(G.n + G.m + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-! ### Component-label specification -/

/-- `L` labels the vertices `0, …, G.n - 1` by their connected components in `G.adj`, with labels
`0, …, c - 1` in the order of the first vertex of each component. -/
def IsCompLabels (G : Graph) (c : ℕ) (L : List ℕ) : Prop :=
  L.length = G.n ∧
  (∀ u < G.n, L.getD u 0 < c) ∧
  (∀ u < G.n, ∀ v < G.n, L.getD u 0 = L.getD v 0 ↔ G.adj.Reachable u v) ∧
  (∀ k < c, ∃ u < G.n, L.getD u 0 = k) ∧
  (∀ u < G.n, ∀ k < L.getD u 0, ∃ v < u, L.getD v 0 = k)

/-- The label of a node is at most its index: the labels below it all appear earlier. -/
theorem IsCompLabels.getD_le {G : Graph} {c : ℕ} {L : List ℕ} (h : IsCompLabels G c L) {u : ℕ}
    (hu : u < G.n) : L.getD u 0 ≤ u := by
  have hsub : Finset.range (L.getD u 0) ⊆ (Finset.range u).image fun v => L.getD v 0 := by
    intro k hk
    obtain ⟨v, hv, hvk⟩ := h.2.2.2.2 u hu k (Finset.mem_range.mp hk)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, hvk⟩
  calc L.getD u 0 = (Finset.range (L.getD u 0)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range u).image fun v => L.getD v 0).card := Finset.card_le_card hsub
    _ ≤ (Finset.range u).card := Finset.card_image_le
    _ = u := Finset.card_range u

/-- Memory assertion: the `G.n` cells at `h` hold valid component labels of `G` for `c`
components. -/
def compLabelsAssn (h : ℕ) (G : Graph) (c : ℕ) : Assn :=
  ⨆ (L : List ℕ), ⌜IsCompLabels G c L⌝ * Assn.list h L

theorem compLabelsAssn_intro {h : ℕ} {G : Graph} {c : ℕ} {L : List ℕ} (hL : IsCompLabels G c L) :
    Assn.list h L ≤ compLabelsAssn h G c * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of L le_rfl)
  rw [Assn.pure_of_holds hL, one_mul]

/-! ### Graph connectivity helpers -/

theorem incNbrList_symm {G : Graph} {u v : ℕ} (h : v ∈ incNbrList G u) : u ∈ incNbrList G v := by
  rw [mem_incNbrList_iff] at h ⊢
  obtain ⟨e, he, hjoin⟩ := h
  exact ⟨e, he, Or.symm hjoin⟩

theorem reachable_of_mem_incNbrList {G : Graph} {u v : ℕ} (h : v ∈ incNbrList G u) :
    G.adj.Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (adj_iff_mem_incNbrList.2 ⟨huv, h⟩)

theorem eq_of_closed_of_reachable {G : Graph} {L : List ℕ}
    (hclosed : ∀ u < G.n, ∀ v ∈ incNbrList G u, L.getD v 0 = L.getD u 0)
    (hG : G.IsValid) {u v : ℕ} (hu : u < G.n) (hr : G.adj.Reachable u v) :
    L.getD u 0 = L.getD v 0 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hmem : b ∈ incNbrList G a := (adj_iff_mem_incNbrList.1 hab).2
    have hb : b < G.n := incNbrList_lt hG hmem
    have heq : L.getD b 0 = L.getD a 0 := hclosed a hu b hmem
    rw [← heq]
    exact ih hb

/-! ### Scanning the neighbours of one vertex -/

/-- Scan the neighbours of `u`: each unvisited neighbour (label `n`) gets label `c` and is pushed
to the queue `q` at `tl`. Returns the updated `tl`. -/
wram_def compScan (o, nb, n, h, q, u, c, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    if mem[h + mem[nb + j]] == n {
      mem[h + mem[nb + j]] := c
      mem[q + tl] := mem[nb + j]
      tl := tl + 1
    }
  }
  return tl
}

/-- Specification of `compScan`: runs `WordRAM.Std.scan n c (L, Qs) (G u)`. -/
def compScanSpec : Spec (ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (n, G, L, Qs, u, c) args => ⨆ (o : ℕ) (nb : ℕ) (h : ℕ) (q : ℕ),
    ⌜args = [o, nb, n, h, q, u, c, Qs.length] ∧ u < n ∧ (∀ x < n, ∀ v ∈ G x, v < n) ∧
      Good n L Qs ∧ c ≤ Qs.length⌝ *
      Assn.adj o nb n G * Assn.list h L * Assn.list q (qcells n Qs)
  post := fun (n, G, L, Qs, u, c) args v => ⨆ (o : ℕ) (nb : ℕ) (h : ℕ) (q : ℕ),
    ⌜args = [o, nb, n, h, q, u, c, Qs.length] ∧ v = (scan n c (L, Qs) (G u)).2.length⌝ *
      Assn.adj o nb n G * Assn.list h (scan n c (L, Qs) (G u)).1 *
      Assn.list q (qcells n (scan n c (L, Qs) (G u)).2)

theorem compScan_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some compScan) :
    Meets w p f (compScanSpec.withCost fun x _ => 45 * (x.2.1 x.2.2.2.2.1).length + 35) := by
  sep_enter ⟨n, G, L, Qs, u, c⟩ with hu hG hgood hc
  sep_apply (adj_eq o nb n G).symm
  have hlo := length_offsets n G
  have hL := hgood.length
  have hO0 : (offsets n G)[u]'(by wr_omega) = start G u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega)]
  have hO1 : (offsets n G)[u + 1]'(by wr_omega) = start G u + (G u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega), start_succ]
  sep_step
  sep_step
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : scan n c (L, Qs) ((G u).take (start G u - start G u)) = (L, Qs) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list h S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list q (qcells n S.2)) hS0).symm
  have hS0' : Qs.length = (scan n c (L, Qs) ((G u).take (start G u - start G u))).2.length := by
    rw [hS0]
  rw [hS0']
  sep_for fun j => ⟨[o, nb, n, h, q, u, c,
      (scan n c (L, Qs) ((G u).take (j - start G u))).2.length,
      start G u, start G u + (G u).length, j], start G u ≤ j,
    35 * (start G u + (G u).length - j) + 5,
    [Assn.list o (offsets n G), Assn.list nb (targets n G),
     Assn.list h (scan n c (L, Qs) ((G u).take (j - start G u))).1,
     Assn.list q (qcells n (scan n c (L, Qs) ((G u).take (j - start G u))).2)]⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start G u + r := ⟨j - start G u, by wr_omega⟩
    have hr : r < (G u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start G u + r + 1 - start G u = r + 1 by wr_omega, scan_take_succ hr]
    have hsub : ∀ v ∈ (G u).take r, v < n := fun v hv => hG u hu v (List.mem_of_mem_take hv)
    have hgS := (scan_spec hsub hgood hc).1
    generalize scan n c (L, Qs) ((G u).take r) = S at hgS ⊢
    obtain ⟨L', Q'⟩ := S
    simp only at hgS ⊢
    have hlt := length_targets n G
    have hsu := start_succ G u
    have hsn := start_mono G (show u + 1 ≤ n by wr_omega)
    have hT : (targets n G)[start G u + r]'(by wr_omega) = (G u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr]
    have hv : (G u).getD r 0 < n := by
      rw [List.getD_eq_getElem _ _ hr]; exact hG u hu _ (List.getElem_mem hr)
    have hL' := hgS.length
    have hql := length_qcells n Q'
    have hv' : (targets n G)[start G u + r]'(by wr_omega) < n := hT ▸ hv
    have hget : L'[(targets n G)[start G u + r]]'(by wr_omega) = L'.getD ((G u).getD r 0) 0 := by
      rw [← hT, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step
    · have hcond' : L'.getD ((G u).getD r 0) 0 = n := hget ▸ hcond
      have hQ := hgS.length_lt hv hcond'
      rw [relax_pos hcond']
      sep_run
      rw [hT]; exact qcells_append n Q' _
    · have hcond' : L'.getD ((G u).getD r 0) 0 ≠ n := hget ▸ hcond
      rw [relax_neg hcond']
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail

/-! ### Invariants for connected components -/

/-- Outer loop invariant of `components` at vertex index `s`. -/
structure CompOuterInv (G : Graph) (s c : ℕ) (Qs L : List ℕ) : Prop where
  s_le : s ≤ G.n
  good : Good G.n L Qs
  c_le : c ≤ Qs.length
  covered : ∀ v < s, v ∈ Qs
  label_lt : ∀ v ∈ Qs, L.getD v 0 < c
  closed : ∀ u ∈ Qs, ∀ v ∈ incNbrList G u, v ∈ Qs ∧ L.getD v 0 = L.getD u 0
  same_reach : ∀ u ∈ Qs, ∀ v ∈ Qs, L.getD u 0 = L.getD v 0 → G.adj.Reachable u v
  attained : ∀ k < c, ∃ u < s, u ∈ Qs ∧ L.getD u 0 = k
  first_ord : ∀ u ∈ Qs, ∀ k < L.getD u 0, ∃ v < u, v ∈ Qs ∧ L.getD v 0 = k

/-- Inner BFS loop invariant of `components` while exploring the component of `s` with label `c`. -/
structure CompInnerInv (G : Graph) (s c hd : ℕ) (Qs L : List ℕ) : Prop where
  s_lt : s < G.n
  good : Good G.n L Qs
  hd_le : hd ≤ Qs.length
  c_lt : c < Qs.length
  src : s ∈ Qs
  src_val : L.getD s 0 = c
  covered : ∀ v < s, v ∈ Qs ∧ L.getD v 0 < c
  label_le : ∀ v ∈ Qs, L.getD v 0 ≤ c
  prev_closed : ∀ u ∈ Qs, L.getD u 0 < c →
    ∀ v ∈ incNbrList G u, v ∈ Qs ∧ L.getD v 0 = L.getD u 0
  done_closed : ∀ u ∈ Qs.take hd, ∀ v ∈ incNbrList G u, v ∈ Qs ∧ L.getD v 0 = L.getD u 0
  cur_reach : ∀ v ∈ Qs, L.getD v 0 = c → G.adj.Reachable s v
  prev_reach : ∀ u ∈ Qs, ∀ v ∈ Qs, L.getD u 0 < c → L.getD u 0 = L.getD v 0 →
    G.adj.Reachable u v
  attained : ∀ k < c, ∃ u < s, u ∈ Qs ∧ L.getD u 0 = k
  prev_ord : ∀ u ∈ Qs, L.getD u 0 < c → ∀ k < L.getD u 0, ∃ v < u, v ∈ Qs ∧ L.getD v 0 = k

theorem compOuterInv_init (G : Graph) :
    CompOuterInv G 0 0 [] (List.replicate G.n G.n) := by
  refine ⟨Nat.zero_le _, ⟨by simp, List.nodup_nil, by simp, ?_, by simp⟩, le_rfl,
    by simp, by simp, by simp, by simp, by simp, by simp⟩
  intro v hv
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  simp

theorem CompOuterInv.step_visited {G : Graph} {s c : ℕ} {Qs L : List ℕ}
    (ho : CompOuterInv G s c Qs L) (hs : s < G.n) (hvis : L.getD s 0 ≠ G.n) :
    CompOuterInv G (s + 1) c Qs L := by
  have hsQ : s ∈ Qs := (ho.good.mem_iff s hs).2 hvis
  refine ⟨by wr_omega, ho.good, ho.c_le, ?_, ho.label_lt, ho.closed, ho.same_reach, ?_, ho.first_ord⟩
  · intro v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ho.covered v hv
    · exact hsQ
  · intro k hk
    obtain ⟨u, hus, huQ, huL⟩ := ho.attained k hk
    exact ⟨u, by wr_omega, huQ, huL⟩

theorem CompOuterInv.start_inner {G : Graph} {s c : ℕ} {Qs L : List ℕ}
    (ho : CompOuterInv G s c Qs L) (hs : s < G.n) (hunvis : L.getD s 0 = G.n) :
    CompInnerInv G s c Qs.length (Qs ++ [s]) (L.set s c) := by
  have hnot : s ∉ Qs := fun h => (ho.good.mem_iff s hs).1 h hunvis
  have hg' : Good G.n (L.set s c) (Qs ++ [s]) := by
    have := ho.good.relax ho.c_le hs
    rwa [relax_pos hunvis] at this
  have hsL : s < L.length := ho.good.length ▸ hs
  have hkeep : ∀ v ∈ Qs, (L.set s c).getD v 0 = L.getD v 0 := fun v hv =>
    getD_set_ne fun h => hnot (h ▸ hv)
  have hcle := ho.c_le
  refine ⟨hs, hg', by simp, by simp; wr_omega, by simp, getD_set_self hsL, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro v hv
    have hvQ := ho.covered v hv
    exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ]; exact ho.label_lt v hvQ⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact Nat.le_of_lt (ho.label_lt v hv)
    · simp only [List.mem_singleton] at hv; subst hv; rw [getD_set_self hsL]
  · intro u hu huL v hv
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨hvQ, hvL⟩ := ho.closed u hu v hv
      exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hkeep u hu, hvL]⟩
    · simp only [List.mem_singleton] at hu; subst hu; rw [getD_set_self hsL] at huL; wr_omega
  · intro u hu v hv
    rw [List.take_append_of_le_length le_rfl, List.take_length] at hu
    obtain ⟨hvQ, hvL⟩ := ho.closed u hu v hv
    exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hkeep u hu, hvL]⟩
  · intro v hv hvL
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv] at hvL; have := ho.label_lt v hv; wr_omega
    · simp only [List.mem_singleton] at hv; subst hv; exact SimpleGraph.Reachable.refl _
  · intro u hu v hv huL huv
    rcases List.mem_append.1 hu with hu | hu
    · rcases List.mem_append.1 hv with hv | hv
      · rw [hkeep u hu, hkeep v hv] at huv
        exact ho.same_reach u hu v hv huv
      · simp only [List.mem_singleton] at hv; subst hv
        rw [getD_set_self hsL] at huv; wr_omega
    · simp only [List.mem_singleton] at hu; subst hu; rw [getD_set_self hsL] at huL; wr_omega
  · intro k hk
    obtain ⟨u, hus, huQ, huL⟩ := ho.attained k hk
    exact ⟨u, hus, List.mem_append_left _ huQ, by rw [hkeep u huQ, huL]⟩
  · intro u hu huL k hk
    rcases List.mem_append.1 hu with hu | hu
    · rw [hkeep u hu] at hk
      obtain ⟨v, hvu, hvQ, hvL⟩ := ho.first_ord u hu k hk
      exact ⟨v, hvu, List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hvL]⟩
    · simp only [List.mem_singleton] at hu; subst hu; rw [getD_set_self hsL] at huL; wr_omega

theorem CompInnerInv.step {G : Graph} (hG : G.IsValid) {s c hd : ℕ} {Qs L : List ℕ}
    (hi : CompInnerInv G s c hd Qs L) (hhd : hd < Qs.length) :
    CompInnerInv G s c (hd + 1)
      (scan G.n c (L, Qs) (incNbrList G (Qs.getD hd 0))).2
      (scan G.n c (L, Qs) (incNbrList G (Qs.getD hd 0))).1 := by
  generalize hu : Qs.getD hd 0 = u
  have huQ : u ∈ Qs := by rw [← hu, List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd
  have htake : Qs.take (hd + 1) = Qs.take hd ++ [u] := by
    rw [← hu, List.getD_eq_getElem _ _ hhd, List.take_add_one, List.getElem?_eq_getElem hhd]; rfl
  obtain ⟨hg', ⟨new, hnew, hnewG, hnewL, hold⟩, hall⟩ :=
    scan_spec (fun v hv => incNbrList_lt hG hv) hi.good (Nat.le_of_lt hi.c_lt)
  generalize hS : scan G.n c (L, Qs) (incNbrList G u) = S at hg' hnew hnewL hold hall
  obtain ⟨L', Q'⟩ := S
  simp only at hg' hnew hnewL hold hall ⊢
  subst hnew
  have hkeep : ∀ v ∈ Qs, L'.getD v 0 = L.getD v 0 := fun v hv =>
    hold v fun h => (hnewG v h).2 hv
  have huc : ∀ v ∈ new, L.getD u 0 = c := by
    intro v hv
    by_contra hne
    have hlt : L.getD u 0 < c := by have := hi.label_le u huQ; wr_omega
    have hvQ := (hi.prev_closed u huQ hlt v (hnewG v hv).1).1
    exact (hnewG v hv).2 hvQ
  refine ⟨hi.s_lt, hg', by simp; wr_omega, by simp; have := hi.c_lt; wr_omega,
    List.mem_append_left _ hi.src, by rw [hkeep s hi.src, hi.src_val], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro v hv
    obtain ⟨hvQ, hvL⟩ := hi.covered v hv
    exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ]; exact hvL⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact hi.label_le v hv
    · rw [hnewL v hv]
  · intro x hx hxL y hy
    rcases List.mem_append.1 hx with hx | hx
    · rw [hkeep x hx] at hxL
      obtain ⟨hyQ, hyL⟩ := hi.prev_closed x hx hxL y hy
      exact ⟨List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hkeep x hx, hyL]⟩
    · rw [hnewL x hx] at hxL; wr_omega
  · intro x hx y hy
    rw [List.take_append_of_le_length (by wr_omega), htake] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxQ : x ∈ Qs := List.mem_of_mem_take hx
      obtain ⟨hyQ, hyL⟩ := hi.done_closed x hx y hy
      exact ⟨List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hkeep x hxQ, hyL]⟩
    · simp only [List.mem_singleton] at hx; subst hx
      have hyQ' : y ∈ Qs ++ new := hall y hy
      refine ⟨hyQ', ?_⟩
      by_cases huLt : L.getD x 0 < c
      · obtain ⟨hyQ, hyL⟩ := hi.prev_closed x huQ huLt y hy
        rw [hkeep y hyQ, hkeep x huQ, hyL]
      · have hxc : L.getD x 0 = c := by have := hi.label_le x huQ; wr_omega
        rw [hkeep x huQ, hxc]
        rcases List.mem_append.1 hyQ' with hyQ | hyN
        · rw [hkeep y hyQ]
          by_contra hne
          have hyLt : L.getD y 0 < c := by have := hi.label_le y hyQ; wr_omega
          have hxEq := (hi.prev_closed y hyQ hyLt x (incNbrList_symm hy)).2
          wr_omega
        · exact hnewL y hyN
  · intro v hv hvL
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv] at hvL; exact hi.cur_reach v hv hvL
    · have hxu : L.getD u 0 = c := huc v hv
      exact (hi.cur_reach u huQ hxu).trans (reachable_of_mem_incNbrList (hnewG v hv).1)
  · intro x hx y hy hxL hxy
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hy with hy | hy
      · rw [hkeep x hx] at hxL hxy; rw [hkeep y hy] at hxy
        exact hi.prev_reach x hx y hy hxL hxy
      · rw [hnewL y hy] at hxy; wr_omega
    · rw [hnewL x hx] at hxL; wr_omega
  · intro k hk
    obtain ⟨x, hxs, hxQ, hxL⟩ := hi.attained k hk
    exact ⟨x, hxs, List.mem_append_left _ hxQ, by rw [hkeep x hxQ, hxL]⟩
  · intro x hx hxL k hk
    rcases List.mem_append.1 hx with hx | hx
    · rw [hkeep x hx] at hxL hk
      obtain ⟨y, hyx, hyQ, hyL⟩ := hi.prev_ord x hx hxL k hk
      exact ⟨y, hyx, List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hyL]⟩
    · rw [hnewL x hx] at hxL; wr_omega

theorem CompInnerInv.finish {G : Graph} {s c : ℕ} {Qs L : List ℕ}
    (hi : CompInnerInv G s c Qs.length Qs L) :
    CompOuterInv G (s + 1) (c + 1) Qs L := by
  have hslt := hi.s_lt
  refine ⟨by wr_omega, hi.good, hi.c_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact (hi.covered v hv).1
    · exact hi.src
  · intro v hv; have := hi.label_le v hv; wr_omega
  · intro u hu v hv
    exact hi.done_closed u (by rw [List.take_length]; exact hu) v hv
  · intro u hu v hv huv
    by_cases hlt : L.getD u 0 < c
    · exact hi.prev_reach u hu v hv hlt huv
    · have huC : L.getD u 0 = c := by have := hi.label_le u hu; wr_omega
      have hvC : L.getD v 0 = c := by wr_omega
      exact (hi.cur_reach u hu huC).symm.trans (hi.cur_reach v hv hvC)
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · obtain ⟨u, hus, huQ, huL⟩ := hi.attained k hk
      exact ⟨u, by wr_omega, huQ, huL⟩
    · exact ⟨s, by wr_omega, hi.src, hi.src_val⟩
  · intro u hu k hk
    by_cases hlt : L.getD u 0 < c
    · exact hi.prev_ord u hu hlt k hk
    · have huC : L.getD u 0 = c := by have := hi.label_le u hu; wr_omega
      have hkc : k < c := by wr_omega
      have hsu : s ≤ u := by
        by_contra hlt'
        have := (hi.covered u (by wr_omega)).2
        wr_omega
      obtain ⟨v, hvs, hvQ, hvL⟩ := hi.attained k hkc
      exact ⟨v, by wr_omega, hvQ, hvL⟩

theorem CompOuterInv.isCompLabels {G : Graph} (hG : G.IsValid) {c : ℕ} {Qs L : List ℕ}
    (ho : CompOuterInv G G.n c Qs L) : IsCompLabels G c L := by
  refine ⟨ho.good.length, fun u hu => ho.label_lt u (ho.covered u hu), ?_, ?_, ?_⟩
  · intro u hu v hv
    constructor
    · intro heq
      exact ho.same_reach u (ho.covered u hu) v (ho.covered v hv) heq
    · intro hr
      exact eq_of_closed_of_reachable (fun x hx y hy => (ho.closed x (ho.covered x hx) y hy).2)
        hG hu hr
  · intro k hk
    obtain ⟨u, hun, -, huL⟩ := ho.attained k hk
    exact ⟨u, hun, huL⟩
  · intro u hu k hk
    obtain ⟨v, hvu, -, hvL⟩ := ho.first_ord u (ho.covered u hu) k hk
    exact ⟨v, hvu, hvL⟩

/-! ### The connected-components procedure -/

/-- Label every vertex `0, …, n - 1` of `G` with its connected-component index `0, …, c - 1`
in first-vertex order, allocating `2 * n` cells from `h`, and return `c`. -/
wram_def components (scanP : ℕ) (o, nb, n, h) {
  for i in 0 .. n {
    mem[h + i] := n
  }
  c := 0
  hd := 0
  tl := 0
  s := 0
  while s < n {
    if mem[h + s] == n {
      mem[h + s] := c
      mem[h + n + tl] := s
      tl := tl + 1
      while hd < tl {
        u := mem[h + n + hd]
        hd := hd + 1
        tl := scanP(o, nb, n, h, h + n, u, c, tl)
      }
      c := c + 1
    }
    s := s + 1
  }
  return c
}

/-- Specification of `components`: from `Assn.adj o nb G.n (incNbrList G)` and `2 * G.n + r` tank
cells at `h`, writes valid component labels of `G` at `h` and returns the number of components. -/
def componentsSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (o : ℕ) (nb : ℕ) (h : ℕ),
    ⌜args = [o, nb, G.n, h] ∧ G.IsValid ∧ h + G.n + G.n < 2 ^ w⌝ *
      Assn.adj o nb G.n (incNbrList G) * Assn.tank h (G.n + G.n + r)
  post := fun (G, r) args c => ⨆ (o : ℕ) (nb : ℕ) (h : ℕ),
    ⌜args = [o, nb, G.n, h]⌝ *
      Assn.adj o nb G.n (incNbrList G) * compLabelsAssn h G c *
      Assn.block (h + G.n) G.n * Assn.tank (h + (G.n + G.n)) r

/-- The explicit step bound of `components`. -/
def componentsCost (n m : ℕ) : ℕ := 170 * n + 90 * m + 85

theorem components_meets {w : ℕ} {p : Program} {f scanP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (components scanP))
    (hscan : Meets w p scanP (compScanSpec.withCost fun x _ =>
      45 * (x.2.1 x.2.2.2.2.1).length + 35)) :
    Meets w p f ((componentsSpec w).withCost fun x _ => componentsCost x.1.n x.1.m) := by
  sep_enter ⟨G, r⟩ with hvalid hfit
  sep_apply Assn.tank_take h (G.n + G.n) r
  sep_apply list_replicate_split h G.n G.n
  sep_apply (congrArg (Assn.list h) (fillD_zero G.n)).symm
  sep_apply (congrArg (Assn.list (h + G.n)) (qcells_nil G.n)).symm
  have hq0 := length_qcells G.n []
  have hf0 := length_fillD G.n 0
  have hstart : start (incNbrList G) G.n = G.m + G.m := start_incNbrList_eq hvalid
  sep_for fun i => ⟨[o, nb, G.n, h, i, 0, 0, 0, 0, 0], i ≤ G.n ∧ (fillD G.n i).length = G.n,
    20 * (G.n - i) + (135 * G.n + 45 * start (incNbrList G) G.n + 55),
    [Assn.adj o nb G.n (incNbrList G), Assn.list h (fillD G.n i),
     Assn.list (h + G.n) (qcells G.n []), Assn.tank (h + (G.n + G.n)) r]⟩
  · sep_run
    · exact fillD_succ G.n i
    · exact length_fillD G.n _
  · clear hinv hinv_1
    have hfill_eq : fillD G.n G.n = List.replicate G.n G.n := by
      refine List.ext_getElem (by simp [fillD]) fun v hv _ => ?_
      simp only [length_fillD] at hv
      simp only [fillD, List.getElem_map, List.getElem_range, List.getElem_replicate, ite_pos' hv]
    rw [hfill_eq]
    sep_step -- c := 0
    sep_step -- hd := 0
    sep_step -- tl := 0
    sep_step -- s := 0
    have hinit := compOuterInv_init G
    sep_while (fun (st : ℕ × ℕ × List ℕ × List ℕ × ℕ) =>
      (⟨[o, nb, G.n, h, G.n, st.2.1, st.2.2.1.length, st.2.2.1.length, st.1, st.2.2.2.2],
        CompOuterInv G st.1 st.2.1 st.2.2.1 st.2.2.2.1,
        55 * (G.n - st.1) + 70 * (G.n - st.2.2.1.length) +
          45 * (start (incNbrList G) G.n - degsum (incNbrList G) st.2.2.1) + 20,
        [Assn.adj o nb G.n (incNbrList G), Assn.list h st.2.2.2.1,
         Assn.list (h + G.n) (qcells G.n st.2.2.1), Assn.tank (h + (G.n + G.n)) r]⟩ : SInv))
      (fun st => G.n - st.1) from (0, 0, [], List.replicate G.n G.n, 0) with ⟨s, c, Qs, L, u⟩
    · have hLlen := hinv.good.length
      have hqlen := length_qcells G.n Qs
      have hQle := hinv.good.length_le
      have hdeg := degsum_le (G := incNbrList G) hinv.good.nodup hinv.good.lt
      have hget : L[s]'(by wr_omega) = L.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      sep_step -- if mem[h + s] == n
      · -- unvisited: start new component c from s
        have hunvis : L.getD s 0 = G.n := hget ▸ hcond_1
        have hQlt := hinv.good.length_lt hcond hunvis
        have hc_le := hinv.c_le
        have hstart_in := hinv.start_inner hcond hunvis
        sep_run
        rw [qcells_append G.n Qs s]
        have htake0 : (Qs ++ [s]).take Qs.length = Qs := by
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        sep_while (fun (x : ℕ × List ℕ × List ℕ × ℕ) =>
            (⟨[o, nb, G.n, h, G.n, c, x.1, x.2.1.length, s, x.2.2.2],
              CompInnerInv G s c x.1 x.2.1 x.2.2.1,
              55 * (G.n - (s + 1)) + 70 * (G.n - x.1) +
                45 * (start (incNbrList G) G.n - degsum (incNbrList G) (x.2.1.take x.1)) + 40,
              [Assn.adj o nb G.n (incNbrList G), Assn.list h x.2.2.1,
               Assn.list (h + G.n) (qcells G.n x.2.1), Assn.tank (h + (G.n + G.n)) r]⟩ : SInv))
          (fun x => G.n - x.1) from (Qs.length, Qs ++ [s], L.set s c, u) with ⟨hd, Qs', L', u'⟩
        · have hgood' := hinv_1.good
          have hle' := hgood'.length_le
          have huQ' : Qs'.getD hd 0 ∈ Qs' := by
            rw [List.getD_eq_getElem _ _ hcond_2]; exact List.getElem_mem hcond_2
          have hun' := hgood'.lt _ huQ'
          have hc_lt' := hinv_1.c_lt
          have hql' := length_qcells G.n Qs'
          have hstep := hinv_1.step hvalid hcond_2
          have hdeg_s := degsum_take_succ (incNbrList G) hcond_2
          have hdeg' := degsum_le (G := incNbrList G)
            (hstep.good.nodup.sublist (List.take_sublist (hd + 1) _))
            (fun x hx => hstep.good.lt x (List.mem_of_mem_take hx))
          have hpre : (scan G.n c (L', Qs') (incNbrList G (Qs'.getD hd 0))).2.take (hd + 1) =
              Qs'.take (hd + 1) := by
            obtain ⟨new, hnew, -⟩ :=
              (scan_spec (fun v hv => incNbrList_lt hvalid hv) hgood' (Nat.le_of_lt hc_lt')).2.1
            rw [hnew, List.take_append_of_le_length (by wr_omega)]
          rw [hpre] at hdeg'
          sep_step -- u := mem[h + n + hd]
          rw [qcells_getElem] at hu_1
          subst hu_1
          sep_step -- hd := hd + 1
          sep_step -- tl := scanP(...)
          · exact fun x _ v hv => incNbrList_lt hvalid hv
          · rw [hpre]; push_cast; wr_omega
        · obtain rfl : hd = Qs'.length := by have := hinv_1.hd_le; wr_omega
          have hfin := hinv_1.finish
          have hQle' := hfin.good.length_le
          have hc_lt' := hinv_1.c_lt
          have hdeg' := degsum_le (G := incNbrList G) hfin.good.nodup hfin.good.lt
          sep_step -- c := c + 1
          sep_step -- s := s + 1
          rw [List.take_length]; push_cast; wr_omega
        · rw [htake0]; wr_omega
      · -- already visited
        have hvis : L.getD s 0 ≠ G.n := hget ▸ hcond_1
        have hnext := hinv.step_visited hcond hvis
        sep_run
    · obtain rfl : s = G.n := by have := hinv.s_le; wr_omega
      have hcomp := hinv.isCompLabels hvalid
      sep_apply compLabelsAssn_intro (h := h) hcomp
      sep_apply Assn.qcells_le_block (h + G.n) G.n Qs
      have hQle := hinv.good.length_le
      have hdeg := degsum_le (G := incNbrList G) hinv.good.nodup hinv.good.lt
      sep_run
  · rw [hstart, componentsCost]; push_cast; wr_omega

/-! ### The module -/

/-- The connected-components module: `compScan` and `components`. -/
def compMod : Module String :=
  ⟨[("compScan", fun _ => compScan),
    ("components", fun idx => components (idx "compScan"))]⟩

theorem compMod_noRand : compMod.NoRand := by
  unfold compMod; wram_no_rand

end MinorDecomp.Wram
