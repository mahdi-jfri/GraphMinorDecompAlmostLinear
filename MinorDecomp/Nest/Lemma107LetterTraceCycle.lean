module

public import MinorDecomp.Nest.ChildMapLemmas
public import MinorDecomp.Nest.Lemma107Layers
public import MinorDecomp.Nest.Lemma107LetterChord
public import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Tracing a cycle through the cells of a sphere

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads each level cycle `D_l` in
the child sphere as a cycle of the map: its trace. Here we trace any cycle `D` of the graph whose
edges lie in cells of a sphere (`letterTraceCycle`).

Walk along `D`. Between two nodes of the map that follow each other on `D`, the edges of `D` stay
in one cell, since two cells share only nodes. The trace takes, for each node, the chord of that
cell from the node to the next one. The labels of the trace are the nodes of `D`, in the order of
`D`, so the trace is a cycle (`letterIsCycle_of_labels`).

Besides the facts that `BandSphere` asks for, we record where each run of `D` sits on the trace
(`seam`). For a run of consecutive vertices of `D`, there are two flags of the trace, the one
before the run and the one after it, such that the labels in between are exactly the nodes of the
run. This is the form in which `LetterRingData.ring_levels` reads the crossings of a seam.
-/

namespace MinorDecomp

@[expose] public section

/-! ## The positions of the nodes on a cycle -/

section NodePos

variable {L : ℕ} {P : ℕ → Bool}

/-- The positions in `0, …, L - 1` where `P` holds, in increasing order. -/
abbrev letterNP (L : ℕ) (P : ℕ → Bool) : List ℕ := (List.range L).filter P

theorem letterNP_mem {x : ℕ} : x ∈ letterNP L P ↔ x < L ∧ P x = true := by
  simp [letterNP, List.mem_filter, List.mem_range]

theorem letterNP_sorted : (letterNP L P).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter P

/-- The positions below `t` come first. -/
theorem letterNP_split {t : ℕ} (ht : t ≤ L) :
    letterNP L P = (List.range t).filter P ++ (List.range' t (L - t)).filter P := by
  rw [← List.filter_append, letterNP, List.range_eq_range', List.range_eq_range']
  congr 1
  have h := @List.range'_append 0 t (L - t) 1
  simp only [Nat.zero_add, Nat.one_mul] at h
  rw [h, Nat.add_sub_cancel' ht]

theorem letterNP_lt {k : ℕ} (hk : k < (letterNP L P).length) : (letterNP L P).getD k 0 < L := by
  rw [List.getD_eq_getElem _ _ hk]
  exact (letterNP_mem.mp (List.getElem_mem hk)).1

theorem letterNP_P {k : ℕ} (hk : k < (letterNP L P).length) :
    P ((letterNP L P).getD k 0) = true := by
  rw [List.getD_eq_getElem _ _ hk]
  exact (letterNP_mem.mp (List.getElem_mem hk)).2

/-- The positions increase. -/
theorem letterNP_mono {k k' : ℕ} (hkk : k < k') (hk' : k' < (letterNP L P).length) :
    (letterNP L P).getD k 0 < (letterNP L P).getD k' 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk']
  exact List.pairwise_iff_getElem.mp letterNP_sorted k k' (by omega) hk' hkk

theorem letterNP_mono_le {k k' : ℕ} (hkk : k ≤ k') (hk' : k' < (letterNP L P).length) :
    (letterNP L P).getD k 0 ≤ (letterNP L P).getD k' 0 := by
  rcases Nat.lt_or_eq_of_le hkk with h | rfl
  · exact (letterNP_mono h hk').le
  · exact le_rfl

/-- Every position where `P` holds is listed. -/
theorem letterNP_of {t : ℕ} (ht : t < L) (hP : P t = true) :
    ∃ k, k < (letterNP L P).length ∧ (letterNP L P).getD k 0 = t := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (letterNP_mem.mpr ⟨ht, hP⟩)
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact he⟩

/-- The number of positions below `t` where `P` holds. -/
abbrev letterNPcnt (P : ℕ → Bool) (t : ℕ) : ℕ := ((List.range t).filter P).length

theorem letterNPcnt_le {t : ℕ} (ht : t ≤ L) : letterNPcnt P t ≤ (letterNP L P).length := by
  rw [letterNP_split ht, List.length_append]; exact Nat.le_add_right _ _

/-- The `k`-th position is below `t` exactly when `k` is below the count of positions below
`t`. -/
theorem letterNP_lt_iff {t : ℕ} (ht : t ≤ L) {k : ℕ} (hk : k < (letterNP L P).length) :
    (letterNP L P).getD k 0 < t ↔ k < letterNPcnt P t := by
  unfold letterNPcnt
  have hsplit := letterNP_split (P := P) ht
  have e := List.getElem_of_eq hsplit hk
  rw [List.getD_eq_getElem _ _ hk]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    rw [List.getElem_append_right hge] at e
    have hm := List.getElem_mem (l := (List.range' t (L - t)).filter P)
      (n := k - ((List.range t).filter P).length) (by
        have := hsplit ▸ hk; simp only [List.length_append] at this; omega)
    rw [← e] at hm
    have := (List.mem_range'_1.mp (List.mem_filter.mp hm).1).1
    omega
  · intro h
    rw [List.getElem_append_left h] at e
    have hm := List.getElem_mem (l := (List.range t).filter P) h
    rw [← e] at hm
    exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem letterNP_le_iff {k k' : ℕ} (hk : k < (letterNP L P).length)
    (hk' : k' < (letterNP L P).length) :
    (letterNP L P).getD k 0 ≤ (letterNP L P).getD k' 0 ↔ k ≤ k' := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := letterNP_mono hlt hk
    omega
  · intro h
    exact letterNP_mono_le h hk'

/-- The steps from the `k`-th position to the next one, around the cycle of length `L`. -/
abbrev letterNPgap (L : ℕ) (P : ℕ → Bool) (k : ℕ) : ℕ :=
  ((letterNP L P).getD ((k + 1) % (letterNP L P).length) 0 + L - (letterNP L P).getD k 0) % L

/-- Going forward from `a` by the steps from `a` to `b` lands on `b`. -/
theorem letter_add_steps {a b L : ℕ} (ha : a < L) (hb : b < L) :
    (a + (b + L - a) % L) % L = b := by
  rw [Nat.add_mod_mod, show a + (b + L - a) = b + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hb]

theorem letter_steps_lt {a b L : ℕ} (hab : a < b) (hb : b < L) : (b + L - a) % L = b - a := by
  rw [show b + L - a = (b - a) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem letter_steps_gt {a b L : ℕ} (hab : b < a) (ha : a < L) : (b + L - a) % L = b + L - a :=
  Nat.mod_eq_of_lt (by omega)

/-- The facts on the positions used below, for `2 ≤ N`. -/
theorem letterNP_facts (h2 : 2 ≤ (letterNP L P).length) :
    0 < L ∧ (letterNP L P).getD 0 0 < (letterNP L P).getD ((letterNP L P).length - 1) 0 ∧
      (letterNP L P).getD ((letterNP L P).length - 1) 0 < L := by
  have h1 := letterNP_lt (L := L) (P := P) (k := (letterNP L P).length - 1) (by omega)
  exact ⟨by omega, letterNP_mono (by omega) (by omega), h1⟩

/-- The gap after the last position wraps around. -/
theorem letterNPgap_last (h2 : 2 ≤ (letterNP L P).length) :
    letterNPgap L P ((letterNP L P).length - 1) =
      (letterNP L P).getD 0 0 + L - (letterNP L P).getD ((letterNP L P).length - 1) 0 := by
  obtain ⟨-, h0, hl⟩ := letterNP_facts h2
  simp only [letterNPgap, Nat.sub_add_cancel (by omega : 1 ≤ (letterNP L P).length), Nat.mod_self]
  exact letter_steps_gt h0 hl

/-- The gap after a position that is not the last one. -/
theorem letterNPgap_mid {k : ℕ} (hk : k + 1 < (letterNP L P).length) :
    letterNPgap L P k = (letterNP L P).getD (k + 1) 0 - (letterNP L P).getD k 0 := by
  simp only [letterNPgap, Nat.mod_eq_of_lt hk]
  exact letter_steps_lt (letterNP_mono (by omega) hk) (letterNP_lt hk)

theorem letterNPgap_pos (h2 : 2 ≤ (letterNP L P).length) {k : ℕ}
    (hk : k < (letterNP L P).length) : 0 < letterNPgap L P k := by
  rcases Nat.lt_or_ge (k + 1) (letterNP L P).length with h | h
  · rw [letterNPgap_mid h]
    have := letterNP_mono (L := L) (P := P) (by omega : k < k + 1) h
    omega
  · obtain rfl : k = (letterNP L P).length - 1 := by omega
    rw [letterNPgap_last h2]
    obtain ⟨-, -, hl⟩ := letterNP_facts h2
    omega

/-- Going forward from the `k`-th position by its gap lands on the next position. -/
theorem letterNP_add_gap (h2 : 2 ≤ (letterNP L P).length) {k : ℕ}
    (hk : k < (letterNP L P).length) :
    ((letterNP L P).getD k 0 + letterNPgap L P k) % L =
      (letterNP L P).getD ((k + 1) % (letterNP L P).length) 0 :=
  letter_add_steps (letterNP_lt hk) (letterNP_lt (Nat.mod_lt _ (by omega)))

/-- Strictly inside a gap, `P` fails. -/
theorem letterNP_gap_off (h2 : 2 ≤ (letterNP L P).length) {k : ℕ}
    (hk : k < (letterNP L P).length) {d : ℕ} (hd1 : 1 ≤ d) (hd : d < letterNPgap L P k) :
    P (((letterNP L P).getD k 0 + d) % L) = false := by
  obtain ⟨hL, h0, hl⟩ := letterNP_facts h2
  by_contra hP
  simp only [Bool.not_eq_false] at hP
  obtain ⟨k', hk', he⟩ := letterNP_of (Nat.mod_lt _ hL) hP
  have hle : ∀ j, j < (letterNP L P).length →
      (letterNP L P).getD j 0 ≤ (letterNP L P).getD k' 0 → j ≤ k' :=
    fun j hj h => (letterNP_le_iff hj hk').mp h
  have hge : ∀ j, j < (letterNP L P).length →
      (letterNP L P).getD k' 0 ≤ (letterNP L P).getD j 0 → k' ≤ j :=
    fun j hj h => (letterNP_le_iff hk' hj).mp h
  rcases Nat.lt_or_ge (k + 1) (letterNP L P).length with h | h
  · rw [letterNPgap_mid h] at hd
    have hk1 := letterNP_lt (L := L) (P := P) h
    rw [Nat.mod_eq_of_lt (by omega)] at he
    have a1 := hle k hk (by omega)
    have a2 := hge (k + 1) h (by omega)
    have a3 : k ≠ k' := by rintro rfl; omega
    have a4 : k' ≠ k + 1 := by rintro rfl; omega
    omega
  · obtain rfl : k = (letterNP L P).length - 1 := by omega
    rw [letterNPgap_last h2] at hd
    have a5 := letterNP_mono_le (L := L) (P := P) (by omega : 0 ≤ k') hk'
    have a6 := letterNP_mono_le (L := L) (P := P) (by omega : k' ≤ (letterNP L P).length - 1)
      (by omega)
    
    rcases Nat.lt_or_ge (((letterNP L P).getD ((letterNP L P).length - 1) 0) + d) L with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at he
      omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at he
      omega

/-- The position `t` lies in the gap after the last position at or before `t`, around the
cycle. -/
theorem letterNP_seg (h2 : 2 ≤ (letterNP L P).length) {t : ℕ} (ht : t < L) :
    ∃ d, d < letterNPgap L P ((letterNPcnt P (t + 1) + (letterNP L P).length - 1) %
        (letterNP L P).length) ∧
      ((letterNP L P).getD ((letterNPcnt P (t + 1) + (letterNP L P).length - 1) %
        (letterNP L P).length) 0 + d) % L = t := by
  obtain ⟨hL, h0, hl⟩ := letterNP_facts h2
  have hc := letterNPcnt_le (L := L) (P := P) (t := t + 1) (by omega)
  rcases Nat.eq_zero_or_pos (letterNPcnt P (t + 1)) with hc0 | hc0
  · rw [hc0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), letterNPgap_last h2]
    have hz := (letterNP_lt_iff (L := L) (P := P) (t := t + 1) (by omega) (k := 0)
      (by omega)).not.mpr (by omega)
    
    refine ⟨t + L - (letterNP L P).getD ((letterNP L P).length - 1) 0, by omega, ?_⟩
    rw [show (letterNP L P).getD ((letterNP L P).length - 1) 0 +
      (t + L - (letterNP L P).getD ((letterNP L P).length - 1) 0) = t + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hk : (letterNPcnt P (t + 1) + (letterNP L P).length - 1) % (letterNP L P).length =
        letterNPcnt P (t + 1) - 1 := by
      rw [show letterNPcnt P (t + 1) + (letterNP L P).length - 1 =
        (letterNPcnt P (t + 1) - 1) + (letterNP L P).length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hk]
    have hle := (letterNP_lt_iff (L := L) (P := P) (t := t + 1) (by omega)
      (k := letterNPcnt P (t + 1) - 1) (by omega)).mpr (by omega)
    rcases Nat.lt_or_ge (letterNPcnt P (t + 1)) (letterNP L P).length with h | h
    · rw [letterNPgap_mid (by omega), Nat.sub_add_cancel hc0]
      have hgt := (letterNP_lt_iff (L := L) (P := P) (t := t + 1) (by omega)
        (k := letterNPcnt P (t + 1)) h).not.mpr (by omega)
      
      refine ⟨t - (letterNP L P).getD (letterNPcnt P (t + 1) - 1) 0, by omega, ?_⟩
      rw [show (letterNP L P).getD (letterNPcnt P (t + 1) - 1) 0 +
        (t - (letterNP L P).getD (letterNPcnt P (t + 1) - 1) 0) = t by omega,
        Nat.mod_eq_of_lt ht]
    · obtain heq : letterNPcnt P (t + 1) = (letterNP L P).length := by omega
      rw [heq, letterNPgap_last h2]
      rw [heq] at hle
      
      refine ⟨t - (letterNP L P).getD ((letterNP L P).length - 1) 0, by omega, ?_⟩
      rw [show (letterNP L P).getD ((letterNP L P).length - 1) 0 +
        (t - (letterNP L P).getD ((letterNP L P).length - 1) 0) = t by omega,
        Nat.mod_eq_of_lt ht]

/-- Stepping back one place from `c` and then forward `d + 1` places lands `d` places after `c`,
around a cycle of length `N`. -/
theorem letter_prev_succ {c d N : ℕ} (hN : 0 < N) :
    ((c + N - 1) % N + d + 1) % N = (c + d) % N := by
  rw [Nat.add_assoc, Nat.mod_add_mod, show c + N - 1 + (d + 1) = (c + d) + N by omega,
    Nat.add_mod_right]

/-- The steps from the place before `c₁` to the place before `c₂`, around a cycle of length `N`,
when `c₁ < c₂` and the two places differ. -/
theorem letter_run_steps {c₁ c₂ N : ℕ} (h1 : c₁ < c₂) (h2 : c₂ ≤ N) (h3 : 1 ≤ c₁ ∨ c₂ < N) :
    (c₂ - 1 + N - (c₁ + N - 1) % N) % N = c₂ - c₁ := by
  rcases Nat.eq_zero_or_pos c₁ with h0 | h0
  · subst h0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
      show c₂ - 1 + N - (N - 1) = c₂ by omega, Nat.mod_eq_of_lt (by omega : c₂ < N)]
    omega
  · rw [show c₁ + N - 1 = (c₁ - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : c₁ - 1 < N), show c₂ - 1 + N - (c₁ - 1) = (c₂ - c₁) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c₂ - c₁ < N)]

end NodePos

/-! ## The cells along a cycle -/

section Cells

variable {G : Graph} {M : NodeMap} {cs : List Cell} {D : Cycle}

/-- Both ends of edge `t` of a cycle lie in a cell that holds the edge. -/
theorem letterCycle_ends (hD : D.IsCycleIn G)
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    {c : Cell} (hc : c ∈ cs) {t : ℕ} (ht : t < D.verts.length)
    (he : D.edges.getD t 0 ∈ c.edges) :
    D.verts.getD t 0 ∈ c.verts ∧ D.verts.getD ((t + 1) % D.verts.length) 0 ∈ c.verts := by
  have hEt : t < D.edges.length := hD.2.1 ▸ ht
  rw [List.getD_eq_getElem _ _ hEt] at he
  obtain ⟨h, h1, h2⟩ := h_edges c hc _ he
  obtain ⟨h', hJ⟩ := hD.2.2.2.2.2 ⟨t, hEt⟩
  simp only [Fin.getElem_fin] at h' hJ
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩
  · rw [e1] at h1; rw [e2] at h2; exact ⟨h2, h1⟩

/-- Across a vertex that is not a node, the cycle stays in one cell. -/
theorem letterCycle_cell_step (hD : D.IsCycleIn G)
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (h_sh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (cell : ℕ → Fin cs.length)
    (hcell : ∀ t < D.verts.length, D.edges.getD t 0 ∈ cs[cell t].edges)
    {t : ℕ} (ht : t < D.verts.length)
    (hv : ¬ M.IsNode (D.verts.getD ((t + 1) % D.verts.length) 0)) :
    cell ((t + 1) % D.verts.length) = cell t := by
  have ht' : (t + 1) % D.verts.length < D.verts.length := Nat.mod_lt _ hD.1
  have h1 := (letterCycle_ends hD h_edges (List.getElem_mem (cell t).2) ht (hcell t ht)).2
  have h2 := (letterCycle_ends hD h_edges (List.getElem_mem (cell _).2) ht' (hcell _ ht')).1
  by_contra hne
  exact hv (h_sh _ _ hne _ h2 h1)

/-- Along a run of vertices that are not nodes, the cycle stays in one cell. -/
theorem letterCycle_cell_run (hD : D.IsCycleIn G)
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (h_sh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v)
    (cell : ℕ → Fin cs.length)
    (hcell : ∀ t < D.verts.length, D.edges.getD t 0 ∈ cs[cell t].edges)
    {u : ℕ} (hu : u < D.verts.length) {m : ℕ}
    (hm : ∀ d, 1 ≤ d → d ≤ m → ¬ M.IsNode (D.verts.getD ((u + d) % D.verts.length) 0)) :
    ∀ d ≤ m, cell ((u + d) % D.verts.length) = cell u := by
  intro d hd
  induction d with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hu]
  | succ d ih =>
    have he : (u + (d + 1)) % D.verts.length = ((u + d) % D.verts.length + 1) % D.verts.length :=
      by rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [he, letterCycle_cell_step hD h_edges h_sh cell hcell (Nat.mod_lt _ hD.1)
      (by rw [← he]; exact hm (d + 1) (by omega) hd), ih (by omega)]

end Cells

/-! ## The trace -/

section Trace

variable {G : Graph} {M : NodeMap} {cs : List Cell}

/-- The trace of a cycle `D` through the cells `cs`. The positions where `P` holds are those of
the nodes. For each node, in the order of `D`, take the chord from it to the next node, in the
cell `cell t` of the edge `t` that leaves it. -/
def letterTrace (refs : ∀ i : Fin cs.length, CellRefinement M cs[i]) (D : Cycle) (P : ℕ → Bool)
    (cell : ℕ → Fin cs.length) : List (Fin M.F) :=
  List.ofFn fun k : Fin (letterNP D.verts.length P).length =>
    (refs (cell ((letterNP D.verts.length P).getD k 0))).chord
      (D.verts.getD ((letterNP D.verts.length P).getD k 0) 0)
      (D.verts.getD ((letterNP D.verts.length P).getD ((k + 1) %
        (letterNP D.verts.length P).length) 0) 0)

theorem letterTrace_length (refs : ∀ i : Fin cs.length, CellRefinement M cs[i]) (D : Cycle)
    (P : ℕ → Bool) (cell : ℕ → Fin cs.length) :
    (letterTrace refs D P cell).length = (letterNP D.verts.length P).length :=
  List.length_ofFn

theorem letterTrace_getElem (refs : ∀ i : Fin cs.length, CellRefinement M cs[i]) (D : Cycle)
    (P : ℕ → Bool) (cell : ℕ → Fin cs.length) {k : ℕ}
    (hk : k < (letterTrace refs D P cell).length) :
    (letterTrace refs D P cell)[k] =
      (refs (cell ((letterNP D.verts.length P).getD k 0))).chord
        (D.verts.getD ((letterNP D.verts.length P).getD k 0) 0)
        (D.verts.getD ((letterNP D.verts.length P).getD ((k + 1) %
          (letterNP D.verts.length P).length) 0) 0) := by
  simp only [letterTrace, List.getElem_ofFn]

/-- The vertices of an arc of a cycle. -/
theorem letterArc_verts {C : Cycle} {p q i : ℕ} (hi : i < (cycleArcPath C p q).verts.length) :
    (cycleArcPath C p q).verts[i] = C.verts.getD ((p + i) % C.verts.length) 0 := by
  simp only [cycleArcPath, List.getElem_map, List.getElem_range]

/-- The edges of an arc of a cycle. -/
theorem letterArc_edges {C : Cycle} {p q i : ℕ} (hi : i < (cycleArcPath C p q).edges.length) :
    (cycleArcPath C p q).edges[i] = C.edges.getD ((p + i) % C.verts.length) 0 := by
  simp only [cycleArcPath, List.getElem_map, List.getElem_range]

theorem letterArc_verts_length {C : Cycle} {p q : ℕ} :
    (cycleArcPath C p q).verts.length = (q + C.verts.length - p) % C.verts.length + 1 := by
  simp [cycleArcPath]

/-- The hypotheses for tracing a cycle `D` through cells `cs`: the conditions on the cells, the
test `P` for the nodes of `D`, a cell `cell t` for each edge `t` of `D`, and at least three
nodes. -/
structure LetterTraceHyp (G : Graph) (M : NodeMap) (cs : List Cell) (D : Cycle) (P : ℕ → Bool)
    (cell : ℕ → Fin cs.length) : Prop where
  edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
    ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts
  uniq : ∀ e (i i' : Fin cs.length), e ∈ cs[i].edges → e ∈ cs[i'].edges → i = i'
  np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports
  sh : ∀ i j : Fin cs.length, i ≠ j → ∀ v ∈ cs[i].verts, v ∈ cs[j].verts → M.IsNode v
  cyc : D.IsCycleIn G
  hP : ∀ t, P t = true ↔ M.IsNode (D.verts.getD t 0)
  hcell : ∀ t < D.verts.length, D.edges.getD t 0 ∈ cs[cell t].edges
  three : 3 ≤ (letterNP D.verts.length P).length

namespace LetterTraceHyp

variable {D : Cycle} {P : ℕ → Bool} {cell : ℕ → Fin cs.length}
  (H : LetterTraceHyp G M cs D P cell)
include H

theorem two : 2 ≤ (letterNP D.verts.length P).length := by have := H.three; omega

theorem node {k : ℕ} (hk : k < (letterNP D.verts.length P).length) :
    M.IsNode (D.verts.getD ((letterNP D.verts.length P).getD k 0) 0) :=
  (H.hP _).mp (letterNP_P hk)

/-- The positions in a gap after a node hold the same cell. -/
theorem seg_cell {k : ℕ} (hk : k < (letterNP D.verts.length P).length) {d : ℕ}
    (hd : d < letterNPgap D.verts.length P k) :
    cell (((letterNP D.verts.length P).getD k 0 + d) % D.verts.length) =
      cell ((letterNP D.verts.length P).getD k 0) := by
  refine letterCycle_cell_run H.cyc H.edges H.sh cell H.hcell (letterNP_lt hk)
    (m := letterNPgap D.verts.length P k - 1) ?_ d (by omega)
  intro d' h1 h2 hn
  have h := (H.hP _).mpr hn
  rw [letterNP_gap_off H.two hk h1 (by omega)] at h
  exact Bool.false_ne_true h

theorem port_cur {k : ℕ} (hk : k < (letterNP D.verts.length P).length) :
    D.verts.getD ((letterNP D.verts.length P).getD k 0) 0 ∈
      cs[cell ((letterNP D.verts.length P).getD k 0)].ports :=
  H.np _ (List.getElem_mem (cell _).2) _ (letterCycle_ends H.cyc H.edges
    (List.getElem_mem (cell _).2) (letterNP_lt hk) (H.hcell _ (letterNP_lt hk))).1 (H.node hk)

theorem port_next {k : ℕ} (hk : k < (letterNP D.verts.length P).length) :
    D.verts.getD ((letterNP D.verts.length P).getD ((k + 1) %
        (letterNP D.verts.length P).length) 0) 0 ∈
      cs[cell ((letterNP D.verts.length P).getD k 0)].ports := by
  have hg := letterNPgap_pos H.two hk
  have hL := H.cyc.1
  have ht : ((letterNP D.verts.length P).getD k 0 + (letterNPgap D.verts.length P k - 1)) %
      D.verts.length < D.verts.length := Nat.mod_lt _ hL
  have hends := (letterCycle_ends H.cyc H.edges (List.getElem_mem (cell _).2) ht
    (H.hcell _ ht)).2
  rw [H.seg_cell hk (d := letterNPgap D.verts.length P k - 1) (by omega), Nat.mod_add_mod,
    Nat.add_assoc, Nat.sub_add_cancel hg, letterNP_add_gap H.two hk] at hends
  exact H.np _ (List.getElem_mem (cell _).2) _ hends (H.node (Nat.mod_lt _ (by omega)))

theorem inj {k k' : ℕ} (hk : k < (letterNP D.verts.length P).length)
    (hk' : k' < (letterNP D.verts.length P).length)
    (h : D.verts.getD ((letterNP D.verts.length P).getD k 0) 0 =
      D.verts.getD ((letterNP D.verts.length P).getD k' 0) 0) : k = k' := by
  rw [List.getD_eq_getElem _ _ (letterNP_lt hk), List.getD_eq_getElem _ _ (letterNP_lt hk')] at h
  have h' := (List.Nodup.getElem_inj_iff H.cyc.2.2.1).mp h
  have a1 := (letterNP_le_iff hk hk').mp h'.le
  have a2 := (letterNP_le_iff hk' hk).mp h'.ge
  omega

theorem ne_next {k : ℕ} (hk : k < (letterNP D.verts.length P).length) :
    D.verts.getD ((letterNP D.verts.length P).getD k 0) 0 ≠
      D.verts.getD ((letterNP D.verts.length P).getD ((k + 1) %
        (letterNP D.verts.length P).length) 0) 0 := by
  intro h
  have := H.inj hk (Nat.mod_lt _ (by omega)) h
  have h3 := H.three
  rcases Nat.lt_or_ge (k + 1) (letterNP D.verts.length P).length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · rw [show k + 1 = (letterNP D.verts.length P).length by omega, Nat.mod_self] at this; omega

variable (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])

theorem lab {k : ℕ} (hk : k < (letterTrace refs D P cell).length) :
    M.lab (letterTrace refs D P cell)[k] =
      some (D.verts.getD ((letterNP D.verts.length P).getD k 0) 0) := by
  have hk' := letterTrace_length refs D P cell ▸ hk
  rw [letterTrace_getElem]
  exact ((refs _).chord_lab _ (H.port_cur hk') _ (H.port_next hk') (H.ne_next hk')).1

theorem lab_t0 {k : ℕ} (hk : k < (letterTrace refs D P cell).length) :
    M.lab (M.t0 (letterTrace refs D P cell)[k]) =
      some (D.verts.getD ((letterNP D.verts.length P).getD ((k + 1) %
        (letterNP D.verts.length P).length) 0) 0) := by
  have hk' := letterTrace_length refs D P cell ▸ hk
  rw [letterTrace_getElem]
  exact ((refs _).chord_lab _ (H.port_cur hk') _ (H.port_next hk') (H.ne_next hk')).2

/-- Every node of `D` is the label of a flag of the trace. -/
theorem node_mem {v : ℕ} (hv : v ∈ D.verts) (hn : M.IsNode v) :
    ∃ k, ∃ hk : k < (letterTrace refs D P cell).length,
      M.lab (letterTrace refs D P cell)[k] = some v := by
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hv
  have hP := (H.hP x).mpr (by rw [List.getD_eq_getElem _ _ hx]; exact hn)
  obtain ⟨k, hk, he⟩ := letterNP_of hx hP
  have hk' : k < (letterTrace refs D P cell).length := by
    rw [letterTrace_length]; exact hk
  exact ⟨k, hk', by rw [H.lab refs hk', he, List.getD_eq_getElem _ _ hx]⟩

/-- The labels of the trace are the nodes of `D`, in the order of `D`. -/
theorem labs :
    ((letterTrace refs D P cell).map fun c => (M.lab c).getD 0) =
      (letterNP D.verts.length P).map fun t => D.verts.getD t 0 := by
  apply List.ext_getElem (by simp [letterTrace_length])
  intro k h1 h2
  rw [List.getElem_map, List.getElem_map, H.lab refs (by simpa using h1), Option.getD_some,
    List.getD_eq_getElem (letterNP D.verts.length P) 0 (by simpa using h2)]

/-- **The trace is a cycle.** -/
theorem isCycle (hM : M.IsValid) : M.IsCycle (letterTrace refs D P cell) := by
  have hnd : ((letterNP D.verts.length P).map fun t => D.verts.getD t 0).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) letterNP_sorted.nodup
    have hx' := (letterNP_mem.mp hx).1
    have hy' := (letterNP_mem.mp hy).1
    rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy'] at hxy
    exact (List.Nodup.getElem_inj_iff H.cyc.2.2.1).mp hxy
  refine letterIsCycle_of_labels hM (ν := (letterNP D.verts.length P).map fun t =>
    D.verts.getD t 0) (by simp [letterTrace_length]) (by simpa using H.three) hnd
    (fun i => ?_) (fun i => ?_)
  · rw [Fin.getElem_fin, H.lab refs i.2, List.getElem_map,
      List.getD_eq_getElem (letterNP D.verts.length P) 0 (by simpa [letterTrace_length] using i.2)]
  · rw [Fin.getElem_fin, H.lab_t0 refs i.2]
    simp only [List.getElem_map, List.length_map]
    rw [List.getD_eq_getElem (letterNP D.verts.length P) 0
        (Nat.mod_lt _ (by have := H.three; omega))]

/-- The labels of the flags of the trace and of their `t0` are vertices of `D`. -/
theorem lab_mem {c : Fin M.F} (hc : c ∈ letterTrace refs D P cell) :
    (∃ v ∈ D.verts, M.lab c = some v) ∧ ∃ v ∈ D.verts, M.lab (M.t0 c) = some v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have hk' := letterTrace_length refs D P cell ▸ hk
  refine ⟨⟨_, ?_, H.lab refs hk⟩, ⟨_, ?_, H.lab_t0 refs hk⟩⟩
  · rw [List.getD_eq_getElem _ _ (letterNP_lt hk')]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (letterNP_lt (Nat.mod_lt _ (by omega)))]
    exact List.getElem_mem _

/-- The labels of the trace are exactly the nodes of `D`. -/
theorem lab_iff (v : ℕ) :
    (∃ c ∈ letterTrace refs D P cell, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v := by
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' := letterTrace_length refs D P cell ▸ hk
    rw [H.lab refs hk] at hv
    cases hv
    refine ⟨?_, H.node hk'⟩
    rw [List.getD_eq_getElem _ _ (letterNP_lt hk')]; exact List.getElem_mem _
  · rintro ⟨hv, hn⟩
    obtain ⟨k, hk, h⟩ := H.node_mem refs hv hn
    exact ⟨_, List.getElem_mem hk, h⟩

/-- A list of nodes in the order of `D` is in the order of the trace. -/
theorem sublist {l : List ℕ} (hl : l.Sublist D.verts) (hn : ∀ v ∈ l, M.IsNode v) :
    l.Sublist ((letterTrace refs D P cell).map fun c => (M.lab c).getD 0) := by
  rw [H.labs refs]
  have hD : D.verts = (List.range D.verts.length).map fun t => D.verts.getD t 0 := by
    apply List.ext_getElem (by simp)
    intro t h1 h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
  rw [hD] at hl
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hl
  refine List.Sublist.map _ ?_
  have hf : l'.filter P = l' := List.filter_eq_self.mpr fun t ht =>
    (H.hP t).mpr (hn _ (List.mem_map_of_mem ht))
  rw [← hf]
  exact hl'.filter P

/-- A list of distinct nodes of `D` is no longer than the trace. -/
theorem length_le {l : List ℕ} (hnd : l.Nodup) (hl : ∀ v ∈ l, v ∈ D.verts ∧ M.IsNode v) :
    l.length ≤ (letterTrace refs D P cell).length := by
  have h := hnd.length_le_of_subset (l₂ := (letterTrace refs D P cell).map fun c =>
    (M.lab c).getD 0) fun v hv => by
      obtain ⟨k, hk, h⟩ := H.node_mem refs (hl v hv).1 (hl v hv).2
      exact List.mem_map.mpr ⟨_, List.getElem_mem hk, by rw [h, Option.getD_some]⟩
  simpa using h

/-- Each flag of the trace is the chord of a cell between two distinct terminals on `D`, and the
cell holds an edge of `D`. -/
theorem chord_of {c : Fin M.F} (hc : c ∈ letterTrace refs D P cell) :
    ∃ t : Fin cs.length, ∃ a ∈ cs[t].ports, ∃ b ∈ cs[t].ports, a ≠ b ∧ a ∈ D.verts ∧
      b ∈ D.verts ∧ (∃ e ∈ D.edges, e ∈ cs[t].edges) ∧ c = (refs t).chord a b := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  have hk' := letterTrace_length refs D P cell ▸ hk
  have h1 := letterNP_lt hk'
  have h2 := letterNP_lt (L := D.verts.length) (P := P) (Nat.mod_lt (k + 1) (by omega : 0 <
    (letterNP D.verts.length P).length))
  refine ⟨_, _, H.port_cur hk', _, H.port_next hk', H.ne_next hk', ?_, ?_,
    ⟨_, ?_, H.hcell _ h1⟩, letterTrace_getElem refs D P cell hk⟩
  · rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (H.cyc.2.1 ▸ h1)]; exact List.getElem_mem _

/-- The flag of the trace whose arc of `D` holds edge `t`: for each cell holding edge `t`, it is
the chord of that cell between two distinct terminals. -/
theorem edge_flag {t : ℕ} (ht : t < D.verts.length) {k : ℕ}
    (hk : k = (letterNPcnt P (t + 1) + (letterNP D.verts.length P).length - 1) %
      (letterNP D.verts.length P).length)
    (t' : Fin cs.length) (he : D.edges.getD t 0 ∈ cs[t'].edges) :
    ∃ hk' : k < (letterTrace refs D P cell).length, ∃ u ∈ cs[t'].ports, ∃ w ∈ cs[t'].ports,
      u ≠ w ∧ (letterTrace refs D P cell)[k] = (refs t').chord u w := by
  have hN := H.three
  have hkN : k < (letterNP D.verts.length P).length := hk ▸ Nat.mod_lt _ (by omega)
  obtain ⟨d, hd, hdt⟩ := letterNP_seg H.two ht
  rw [← hk] at hd hdt
  have hc := H.seg_cell hkN hd
  rw [hdt] at hc
  obtain rfl := (H.uniq _ _ _ he (H.hcell t ht)).trans hc
  exact ⟨by rw [letterTrace_length]; exact hkN, _, H.port_cur hkN, _, H.port_next hkN,
    H.ne_next hkN, letterTrace_getElem refs D P cell _⟩

/-- **The trace matches `D`.** Each edge of `D` lies on the arc of `D` between two nodes that
follow each other. The arc lies in one cell, and its chord is a flag of the trace. -/
theorem chordMatch : PieceChordMatch G M cs refs D (letterTrace refs D P cell) := by
  intro e he
  have hL := H.cyc.1
  have hN := H.three
  obtain ⟨t, htE, rfl⟩ := List.mem_iff_getElem.mp he
  have ht : t < D.verts.length := H.cyc.2.1 ▸ htE
  obtain ⟨d, hd, hdt⟩ := letterNP_seg H.two ht
  generalize hk : (letterNPcnt P (t + 1) + (letterNP D.verts.length P).length - 1) %
    (letterNP D.verts.length P).length = k at hd hdt
  have hkN : k < (letterNP D.verts.length P).length := hk ▸ Nat.mod_lt _ (by omega)
  have hp := letterNP_lt (L := D.verts.length) (P := P) hkN
  have hq := letterNP_lt (L := D.verts.length) (P := P)
    (Nat.mod_lt (k + 1) (by omega : 0 < (letterNP D.verts.length P).length))
  have hpq : (letterNP D.verts.length P).getD k 0 ≠ (letterNP D.verts.length P).getD
      ((k + 1) % (letterNP D.verts.length P).length) 0 := fun h => H.ne_next hkN (by rw [h])
  obtain ⟨-, -, hQ, -, hfirst, hlast, hverts, hedges⟩ := cycleArcPath_props H.cyc hp hq hpq
  have hg := letterNPgap_pos H.two hkN
  -- Inside the arc there are no nodes.
  have hoff : ∀ i (hi : i < (cycleArcPath D ((letterNP D.verts.length P).getD k 0)
      ((letterNP D.verts.length P).getD ((k + 1) % (letterNP D.verts.length P).length)
        0)).verts.length),
      1 ≤ i → i < letterNPgap D.verts.length P k →
      ¬ M.IsNode ((cycleArcPath D ((letterNP D.verts.length P).getD k 0)
        ((letterNP D.verts.length P).getD ((k + 1) %
          (letterNP D.verts.length P).length) 0)).verts[i]) := by
    intro i hi h1 h2 hn
    rw [letterArc_verts] at hn
    have h := (H.hP _).mpr hn
    rw [letterNP_gap_off H.two hkN h1 h2] at h
    exact Bool.false_ne_true h
  refine ⟨_, hQ, (hedges _).mpr ⟨d, hd, by simp only [hdt]⟩, fun v hv => ?_, fun e' he' => ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨d', -, rfl⟩ := (hverts v).mp hv
    exact List.getElem_mem _
  · obtain ⟨d', -, rfl⟩ := (hedges e').mp he'
    exact List.getElem_mem _
  · rw [hfirst, ← List.getD_eq_getElem _ 0 hp]; exact H.node hkN
  · rw [hlast, ← List.getD_eq_getElem _ 0 hq]; exact H.node (Nat.mod_lt _ (by omega))
  intro p' q' hpq' hq' he' hn1 hn2 _ k' hk'
  have hlen := letterArc_verts_length (C := D) (p := (letterNP D.verts.length P).getD k 0)
    (q := (letterNP D.verts.length P).getD ((k + 1) % (letterNP D.verts.length P).length) 0)
  have hp0 : p' = 0 := by
    by_contra h0
    exact hoff p' (by omega) (by omega) (by simp only [letterNPgap]; omega) hn1
  have hqg : q' = letterNPgap D.verts.length P k := by
    by_contra h0
    exact hoff q' hq' (by omega) (by simp only [letterNPgap] at h0 ⊢; omega) hn2
  subst hp0 hqg
  simp only [letterArc_edges, Nat.add_zero, Nat.mod_eq_of_lt hp] at hk'
  obtain rfl := H.uniq _ _ _ hk' (H.hcell _ hp)
  have hkΓ : k < (letterTrace refs D P cell).length := by rw [letterTrace_length]; exact hkN
  refine ⟨_, List.getElem_mem hkΓ, ?_⟩
  rw [letterTrace_getElem]
  simp only [letterArc_verts, Nat.add_zero, Nat.mod_eq_of_lt hp, letterNP_add_gap H.two hkN]
  rfl

/-- **Where a run of `D` sits on the trace.** Take a run of positions `s, …, s + m - 1` of `D`,
with a node inside and a node outside. There are two flags of the trace, `b` for the edge
entering the run and `a` for the edge leaving it, such that the labels after `b` up to `a` are
the nodes of the run, and the other labels are not. -/
theorem seam {s m : ℕ} (hs : 1 ≤ s) (hsm : s + m ≤ D.verts.length)
    (hin : ∃ x, s ≤ x ∧ x < s + m ∧ M.IsNode (D.verts.getD x 0))
    (hout : ∃ y < D.verts.length, (y < s ∨ s + m ≤ y) ∧ M.IsNode (D.verts.getD y 0)) :
    ∃ (b a : ℕ) (hb : b < (letterTrace refs D P cell).length)
      (ha : a < (letterTrace refs D P cell).length),
      (∀ t : Fin cs.length, D.edges.getD (s - 1) 0 ∈ cs[t].edges →
        ∃ u ∈ cs[t].ports, ∃ w ∈ cs[t].ports, u ≠ w ∧
          (letterTrace refs D P cell)[b] = (refs t).chord u w) ∧
      (∀ t : Fin cs.length, D.edges.getD (s + m - 1) 0 ∈ cs[t].edges →
        ∃ u ∈ cs[t].ports, ∃ w ∈ cs[t].ports, u ≠ w ∧
          (letterTrace refs D P cell)[a] = (refs t).chord u w) ∧
      ∀ d < (letterTrace refs D P cell).length, ∃ x < D.verts.length,
        M.lab ((letterTrace refs D P cell)[(b + d + 1) % (letterTrace refs D P cell).length]'
          (Nat.mod_lt _ (by omega))) = some (D.verts.getD x 0) ∧
        (d < (a + (letterTrace refs D P cell).length - b) % (letterTrace refs D P cell).length ↔
          s ≤ x ∧ x < s + m) := by
  have hN := H.three
  have hlen := letterTrace_length refs D P cell
  have hc1 := letterNPcnt_le (L := D.verts.length) (P := P) (t := s) (by omega)
  have hc2 := letterNPcnt_le (L := D.verts.length) (P := P) (t := s + m) hsm
  -- A node inside the run and a node outside it.
  obtain ⟨x, hx1, hx2, hxn⟩ := hin
  obtain ⟨k0, hk0, hk0e⟩ := letterNP_of (L := D.verts.length) (by omega) ((H.hP x).mpr hxn)
  have a1 := (letterNP_lt_iff (P := P) (t := s) (by omega) hk0).not.mp (by omega)
  have a2 := (letterNP_lt_iff (P := P) (t := s + m) hsm hk0).mp (by omega)
  obtain ⟨y, hy, hy1, hyn⟩ := hout
  obtain ⟨k1, hk1, hk1e⟩ := letterNP_of (L := D.verts.length) hy ((H.hP y).mpr hyn)
  have a3 : 1 ≤ letterNPcnt P s ∨ letterNPcnt P (s + m) < (letterNP D.verts.length P).length := by
    rcases hy1 with h | h
    · exact Or.inl (by
        have := (letterNP_lt_iff (P := P) (t := s) (by omega) hk1).mp (by omega); omega)
    · exact Or.inr (by
        have := (letterNP_lt_iff (P := P) (t := s + m) hsm hk1).not.mp (by omega); omega)
  -- The two flags.
  have hbk : (letterNPcnt P (s - 1 + 1) + (letterNP D.verts.length P).length - 1) %
      (letterNP D.verts.length P).length = (letterNPcnt P s + (letterNP D.verts.length P).length
        - 1) % (letterNP D.verts.length P).length := by rw [Nat.sub_add_cancel hs]
  have hak : (letterNPcnt P (s + m - 1 + 1) + (letterNP D.verts.length P).length - 1) %
      (letterNP D.verts.length P).length = letterNPcnt P (s + m) - 1 := by
    rw [Nat.sub_add_cancel (by omega), show letterNPcnt P (s + m) +
      (letterNP D.verts.length P).length - 1 = (letterNPcnt P (s + m) - 1) +
        (letterNP D.verts.length P).length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hbN : (letterNPcnt P s + (letterNP D.verts.length P).length - 1) %
      (letterNP D.verts.length P).length < (letterTrace refs D P cell).length :=
    hlen ▸ Nat.mod_lt _ (by omega)
  refine ⟨_, letterNPcnt P (s + m) - 1, hbN, by omega,
    fun t he => (H.edge_flag refs (by omega) hbk.symm t he).2,
    fun t he => (H.edge_flag refs (by omega) hak.symm t he).2, fun d hd => ?_⟩
  simp only [hlen] at hd ⊢
  -- The index of the label.
  have hi := letter_prev_succ (c := letterNPcnt P s) (d := d)
    (N := (letterNP D.verts.length P).length) (by omega)
  have hdiff := letter_run_steps (c₁ := letterNPcnt P s) (c₂ := letterNPcnt P (s + m))
    (N := (letterNP D.verts.length P).length) (by omega) hc2 a3
  have hiN : (letterNPcnt P s + d) % (letterNP D.verts.length P).length <
      (letterNP D.verts.length P).length := Nat.mod_lt _ (by omega)
  refine ⟨(letterNP D.verts.length P).getD ((letterNPcnt P s + d) %
    (letterNP D.verts.length P).length) 0, letterNP_lt hiN, ?_, ?_⟩
  · rw [H.lab refs, hi]
  rw [hdiff]
  have b1 := letterNP_lt_iff (P := P) (t := s) (by omega) hiN
  have b2 := letterNP_lt_iff (P := P) (t := s + m) hsm hiN
  rcases Nat.lt_or_ge (letterNPcnt P s + d) (letterNP D.verts.length P).length with h | h
  · rw [Nat.mod_eq_of_lt h] at b1 b2 ⊢
    constructor
    · intro hd'
      exact ⟨by by_contra h'; push Not at h'; have := b1.mp h'; omega, b2.mpr (by omega)⟩
    · rintro ⟨h1, h2⟩
      have := b2.mp h2
      omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at b1 b2 ⊢
    constructor
    · intro hd'; omega
    · rintro ⟨h1, -⟩
      have := b1.mpr (by omega)
      omega

end LetterTraceHyp

/-- **The facts of a trace** `Γ` of a cycle `D` through the cells `cs`, as `letterTraceCycle`
gives them. -/
def LetterTraceProps (G : Graph) (M : NodeMap) (cs : List Cell)
    (refs : ∀ i : Fin cs.length, CellRefinement M cs[i]) (D : Cycle) (Γ : List (Fin M.F)) :
    Prop :=
  M.IsCycle Γ ∧
  (∀ l : List ℕ, l.Nodup → (∀ v ∈ l, v ∈ D.verts ∧ M.IsNode v) → l.length ≤ Γ.length) ∧
  (∀ c ∈ Γ, (∃ v ∈ D.verts, M.lab c = some v) ∧ ∃ v ∈ D.verts, M.lab (M.t0 c) = some v) ∧
  (∀ v, (∃ c ∈ Γ, M.lab c = some v) ↔ v ∈ D.verts ∧ M.IsNode v) ∧
  PieceChordMatch G M cs refs D Γ ∧
  (∀ l : List ℕ, l.Sublist D.verts → (∀ v ∈ l, M.IsNode v) →
    l.Sublist (Γ.map fun c => (M.lab c).getD 0)) ∧
  (∀ c ∈ Γ, ∃ t : Fin cs.length, ∃ a ∈ cs[t].ports, ∃ b ∈ cs[t].ports, a ≠ b ∧
    a ∈ D.verts ∧ b ∈ D.verts ∧ (∃ e ∈ D.edges, e ∈ cs[t].edges) ∧
    c = (refs t).chord a b) ∧
  ∀ s m, 1 ≤ s → s + m ≤ D.verts.length →
    (∃ x, s ≤ x ∧ x < s + m ∧ M.IsNode (D.verts.getD x 0)) →
    (∃ y < D.verts.length, (y < s ∨ s + m ≤ y) ∧ M.IsNode (D.verts.getD y 0)) →
    ∃ (b a : ℕ) (hb : b < Γ.length) (ha : a < Γ.length),
      (∀ t : Fin cs.length, D.edges.getD (s - 1) 0 ∈ cs[t].edges →
        ∃ u ∈ cs[t].ports, ∃ w ∈ cs[t].ports, u ≠ w ∧ Γ[b] = (refs t).chord u w) ∧
      (∀ t : Fin cs.length, D.edges.getD (s + m - 1) 0 ∈ cs[t].edges →
        ∃ u ∈ cs[t].ports, ∃ w ∈ cs[t].ports, u ≠ w ∧ Γ[a] = (refs t).chord u w) ∧
      ∀ d < Γ.length, ∃ x < D.verts.length,
        M.lab (Γ[(b + d + 1) % Γ.length]'(Nat.mod_lt _ (by omega))) =
          some (D.verts.getD x 0) ∧
        (d < (a + Γ.length - b) % Γ.length ↔ s ≤ x ∧ x < s + m)

/-- **The trace of a cycle** (Lemma 10.7). Let `D` be a cycle of `G` whose edges
lie in the cells `cs` of a valid map, with at least three nodes. Then there is a cycle `Γ` of the
map, the trace of `D`, such that:

* the labels of `Γ` are the nodes of `D`, in the order of `D` (so `Γ` is as long as any list of
  distinct nodes of `D`);
* `Γ` matches `D` (`PieceChordMatch`);
* each flag of `Γ` is the chord of a cell between two distinct terminals on `D`, in a cell that
  holds an edge of `D`;
* a run of positions `s, …, s + m - 1` of `D` with a node inside and a node outside sits on `Γ`
  between the flag `b` of the edge entering the run and the flag `a` of the edge leaving it. -/
theorem letterTraceCycle {G : Graph} {M : NodeMap} (hM : M.IsValid) {cs : List Cell}
    (refs : ∀ i : Fin cs.length, CellRefinement M cs[i])
    (h_edges : ∀ c ∈ cs, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (h_edisj : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ → ∀ e, e ∈ cs[k₁].edges → e ∉ cs[k₂].edges)
    (h_np : ∀ c ∈ cs, ∀ v ∈ c.verts, M.IsNode v → v ∈ c.ports)
    (h_sh : ∀ k₁ k₂ : Fin cs.length, k₁ ≠ k₂ →
      ∀ v ∈ cs[k₁].verts, v ∈ cs[k₂].verts → M.IsNode v)
    {D : Cycle} (hD : D.IsCycleIn G)
    (hD_cov : ∀ e ∈ D.edges, ∃ k : Fin cs.length, e ∈ cs[k].edges)
    {l₀ : List ℕ} (hl₀ : l₀.Nodup) (hl₀3 : 3 ≤ l₀.length)
    (hl₀D : ∀ v ∈ l₀, v ∈ D.verts ∧ M.IsNode v) :
    ∃ Γ : List (Fin M.F), LetterTraceProps G M cs refs D Γ := by
  classical
  -- The test for the nodes, and a cell for each edge of `D`.
  let P : ℕ → Bool := fun t => decide (M.IsNode (D.verts.getD t 0))
  have hL := hD.1
  have hE0 : D.edges.getD 0 0 ∈ D.edges := by
    rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact hL)]; exact List.getElem_mem _
  obtain ⟨k₀, -⟩ := hD_cov _ hE0
  have hex : ∀ t, ∃ k : Fin cs.length, t < D.verts.length → D.edges.getD t 0 ∈ cs[k].edges := by
    intro t
    by_cases ht : t < D.verts.length
    · have hE : D.edges.getD t 0 ∈ D.edges := by
        rw [List.getD_eq_getElem _ _ (by rw [hD.2.1]; exact ht)]; exact List.getElem_mem _
      obtain ⟨k, hk⟩ := hD_cov _ hE
      exact ⟨k, fun _ => hk⟩
    · exact ⟨k₀, fun h => absurd h ht⟩
  choose cell hcell using hex
  -- At least three nodes.
  have h3 : 3 ≤ (letterNP D.verts.length P).length := by
    have h := hl₀.length_le_of_subset (l₂ := (letterNP D.verts.length P).map fun t =>
      D.verts.getD t 0) fun v hv => by
        obtain ⟨hvD, hvn⟩ := hl₀D v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hvD
        refine List.mem_map.mpr ⟨x, letterNP_mem.mpr ⟨hx, ?_⟩, List.getD_eq_getElem _ _ hx⟩
        simp only [P, decide_eq_true_eq, List.getD_eq_getElem _ _ hx]
        exact hvn
    simp only [List.length_map] at h
    omega
  have H : LetterTraceHyp G M cs D P cell :=
    { edges := h_edges
      uniq := fun e i i' h h' => by
        by_contra hne
        exact h_edisj i i' hne e h h'
      np := h_np
      sh := h_sh
      cyc := hD
      hP := fun t => by simp only [P, decide_eq_true_eq]
      hcell := fun t ht => hcell t ht
      three := h3 }
  exact ⟨letterTrace refs D P cell, H.isCycle refs hM, fun l hnd hl => H.length_le refs hnd hl,
    fun c hc => H.lab_mem refs hc, H.lab_iff refs, H.chordMatch refs,
    fun l hl hn => H.sublist refs hl hn, fun c hc => H.chord_of refs hc,
    fun s m hs hsm hin hout => H.seam refs hs hsm hin hout⟩

end Trace

end

end MinorDecomp
