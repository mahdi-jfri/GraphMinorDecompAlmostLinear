module

public import MinorDecomp.Wram.Induced
import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook

/-!
# The simple shadow

This file implements and verifies a linear-time simple-shadow procedure on the word RAM (Section 4:
"Path searches and lean decompositions use the simple shadow").

Given a valid graph `G` (possibly with loops and parallel edges) in incidence arrays
`incAssn o nb eb G` (bucketed by vertex in linear time by `incBuild`), `simpleShadow` scans each
vertex `u = 0, …, G.n - 1` and its incidences `(v, eid)`:
* loops (`u = v`) and reverse directions (`v < u`) are skipped;
* for `u < v`, an `O(n)` timestamp array `last[0 .. n - 1]` (initialized once to `n`) records
  whether neighbour `v` has already been emitted for `u`. On the first copy (`last[v] ≠ u`), it
  sets `last[v] := u`, emits edge `(u, v)` into `G'.encode`, and records its original edge number
  `eid` in `origE`.

Thus `G'` is simple (`G'.IsSimple`), has the same vertex set and adjacency (`G'.n = G.n` and
`G'.adj = G.adj`), keeps the first edge in input order from each parallel class together with its
original edge number, allocates `2 + 3 * G.m + G.n` cells from the tank, and runs in
`O(G.n + G.m + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-! ### Specification of the simple shadow -/

/-- `G'` with original edge numbers `origE` is a simple shadow of `G`: it has the same vertex count
and adjacency, is simple, and each edge `k` of `G'` comes from original edge `origE[k]` of `G`. -/
def IsSimpleShadow (G G' : Graph) (origE : List ℕ) : Prop :=
  G'.n = G.n ∧ G'.IsSimple ∧ G'.adj = G.adj ∧
  origE.length = G'.m ∧ origE.Nodup ∧
  ∀ k < G'.m, origE.getD k 0 < G.m ∧
    Joins (G.edges.getD (origE.getD k 0) (0, 0))
      (G'.edges.getD k (0, 0)).1 (G'.edges.getD k (0, 0)).2

/-- Memory assertion for the output of `simpleShadow` at `h`: `G'.encode` at `h` (in `2 + 2 * G.m`
cells), `origE` at `h + 2 + 2 * G.m` (in `G.m` cells), and `G.n` scratch cells after. -/
def simpleShadowAssn (h : ℕ) (G : Graph) : Assn :=
  ⨆ (G' : Graph) (origE : List ℕ),
    ⌜IsSimpleShadow G G' origE ∧ G'.m ≤ G.m⌝ *
    Assn.list h G'.encode *
    Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) *
    Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
    Assn.block (h + 1 + 1 + (G.m + G.m) + G'.m) (G.m - G'.m) *
    Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n

theorem simpleShadowAssn_intro {h : ℕ} {G G' : Graph} {origE last : List ℕ}
    (hS : IsSimpleShadow G G' origE) (hm : G'.m ≤ G.m) (hlast : last.length = G.n) :
    (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells G'.edges)) *
      Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m origE) *
      Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) last ≤
    simpleShadowAssn h G * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of G' (Assn.le_iSup_of origE le_rfl))
  rw [Assn.pure_of_holds ⟨hS, hm⟩, one_mul, list_encode_eq h G']
  have h1 := list_padList_le (h + 1 + 1) (G.m + G.m) (xs := edgeCells G'.edges)
    (by rw [length_edgeCells]; exact Nat.add_le_add hm hm)
  rw [length_edgeCells] at h1
  have h2 := list_padList_le (h + 1 + 1 + (G.m + G.m)) G.m (xs := origE) (by rw [hS.2.2.2.1]; exact hm)
  rw [hS.2.2.2.1] at h2
  have h3 := Assn.list_le_block (a := h + 1 + 1 + (G.m + G.m) + G.m) hlast
  have hle : (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells G'.edges)) *
      Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m origE) *
      Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) last ≤
      (h ↦ G'.n) * (h + 1 ↦ G'.m) *
      (Assn.list (h + 1 + 1) (edgeCells G'.edges) *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m))) *
      (Assn.list (h + 1 + 1 + (G.m + G.m)) origE *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G'.m) (G.m - G'.m)) *
      Assn.block (h + 1 + 1 + (G.m + G.m) + G.m) G.n := by
    apply Assn.mul_le_mul_of_le
    · apply Assn.mul_le_mul_of_le
      · apply Assn.mul_le_mul_of_le le_rfl h1
      · exact h2
    · exact h3
  refine le_trans hle (le_of_eq (by ac_rfl))

/-! ### Pure step and scan functions -/

/-- Process one incidence `(v, eid)` of vertex `u`. -/
def shadowStep (u : ℕ) (st : List ℕ × List (ℕ × ℕ) × List ℕ) (inc : ℕ × ℕ) :
    List ℕ × List (ℕ × ℕ) × List ℕ :=
  if u < inc.1 then
    if st.1.getD inc.1 0 = u then st
    else (st.1.set inc.1 u, st.2.1 ++ [(u, inc.1)], st.2.2 ++ [inc.2])
  else st

/-- Process a list of incidences of vertex `u`. -/
def shadowScanList (u : ℕ) (st : List ℕ × List (ℕ × ℕ) × List ℕ) (incs : List (ℕ × ℕ)) :
    List ℕ × List (ℕ × ℕ) × List ℕ :=
  incs.foldl (shadowStep u) st

theorem shadowScanList_take_succ (u : ℕ) (st : List ℕ × List (ℕ × ℕ) × List ℕ)
    {incs : List (ℕ × ℕ)} {r : ℕ} (hr : r < incs.length) :
    shadowScanList u st (incs.take (r + 1)) =
      shadowStep u (shadowScanList u st (incs.take r)) (incs.getD r (0, 0)) := by
  simp only [shadowScanList, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]

/-! ### Invariants for `shadowScan` and `simpleShadow` -/

/-- Helper: two pairs joined by the same edge have the same unordered pair `Sym2`. -/
theorem sym2_eq_of_joins {e : ℕ × ℕ} {a b c d : ℕ} (h1 : Joins e a b) (h2 : Joins e c d) :
    s(a, b) = s(c, d) := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, h4]
  · rw [h3, h4]; exact Sym2.eq_swap
  · rw [h3, h4]; exact Sym2.eq_swap
  · rw [h3, h4]

/-- State invariant during vertex `u`'s scan (and at the start/end of vertex `u`). -/
structure ShadowInv (G : Graph) (u : ℕ) (last : List ℕ) (es : List (ℕ × ℕ)) (oe : List ℕ) : Prop where
  last_len : last.length = G.n
  last_bound : ∀ v < G.n, last.getD v 0 = G.n ∨ last.getD v 0 ≤ u
  len_eq : es.length = oe.length
  edges_ok : ∀ e ∈ es, e.1 ≤ u ∧ e.1 < e.2 ∧ e.2 < G.n
  nodup_sym2 : (es.map fun e => s(e.1, e.2)).Nodup
  orig_ok : ∀ i < es.length, oe.getD i 0 < G.m ∧
    Joins (G.edges.getD (oe.getD i 0) (0, 0)) (es.getD i (0, 0)).1 (es.getD i (0, 0)).2
  last_iff : ∀ v < G.n, u < v → (last.getD v 0 = u ↔ (u, v) ∈ es)
  prev_complete : ∀ a < u, ∀ b < G.n, a < b → (G.adj.Adj a b ↔ (a, b) ∈ es)

/-- Outer invariant before scanning vertex `k` (`0 ≤ k ≤ G.n`). -/
structure ShadowOuterInv (G : Graph) (k : ℕ) (last : List ℕ) (es : List (ℕ × ℕ)) (oe : List ℕ) :
    Prop where
  k_le : k ≤ G.n
  last_len : last.length = G.n
  last_bound : ∀ v < G.n, last.getD v 0 = G.n ∨ last.getD v 0 < k
  len_eq : es.length = oe.length
  edges_ok : ∀ e ∈ es, e.1 < k ∧ e.1 < e.2 ∧ e.2 < G.n
  nodup_sym2 : (es.map fun e => s(e.1, e.2)).Nodup
  orig_ok : ∀ i < es.length, oe.getD i 0 < G.m ∧
    Joins (G.edges.getD (oe.getD i 0) (0, 0)) (es.getD i (0, 0)).1 (es.getD i (0, 0)).2
  prev_complete : ∀ a < k, ∀ b < G.n, a < b → (G.adj.Adj a b ↔ (a, b) ∈ es)

theorem ShadowInv.orig_nodup {G : Graph} {u : ℕ} {last : List ℕ} {es : List (ℕ × ℕ)} {oe : List ℕ}
    (h : ShadowInv G u last es oe) : oe.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  simp only [Fin.mk.injEq]
  have hi' : i < es.length := h.len_eq ▸ hi
  have hj' : j < es.length := h.len_eq ▸ hj
  have hgi : oe.getD i 0 = oe[i] := List.getD_eq_getElem _ _ hi
  have hgj : oe.getD j 0 = oe[j] := List.getD_eq_getElem _ _ hj
  have h1 := (h.orig_ok i hi').2
  have h2 := (h.orig_ok j hj').2
  rw [hgi, heq, ← hgj] at h1
  have hsym := sym2_eq_of_joins h1 h2
  have hmap : (es.map fun e => s(e.1, e.2))[i]'(by simp [hi']) =
      (es.map fun e => s(e.1, e.2))[j]'(by simp [hj']) := by
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem _ (0, 0) hi', ← List.getD_eq_getElem _ (0, 0) hj']
    exact hsym
  exact (List.Nodup.getElem_inj_iff h.nodup_sym2).1 hmap

theorem ShadowInv.orig_lt {G : Graph} {u : ℕ} {last : List ℕ} {es : List (ℕ × ℕ)} {oe : List ℕ}
    (h : ShadowInv G u last es oe) : ∀ x ∈ oe, x < G.m := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < es.length := h.len_eq ▸ hi
  rw [← List.getD_eq_getElem _ 0 hi]
  exact (h.orig_ok i hi').1

theorem ShadowInv.length_le {G : Graph} {u : ℕ} {last : List ℕ} {es : List (ℕ × ℕ)} {oe : List ℕ}
    (h : ShadowInv G u last es oe) : es.length ≤ G.m := by
  rw [h.len_eq]
  exact length_le_of_nodup h.orig_nodup h.orig_lt

theorem ShadowInv.length_lt_of_new {G : Graph} {u v eid : ℕ} {last : List ℕ} {es : List (ℕ × ℕ)}
    {oe : List ℕ} (h : ShadowInv G u last es oe) (hv : v < G.n) (huv : u < v)
    (hlast : last.getD v 0 ≠ u) (heid : eid < G.m)
    (hjoin : Joins (G.edges.getD eid (0, 0)) u v) : es.length < G.m := by
  have hnotmem : eid ∉ oe := by
    intro hmem
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
    have hi' : i < es.length := h.len_eq ▸ hi
    have hgi : oe.getD i 0 = eid := by rw [List.getD_eq_getElem _ _ hi, hie]
    have hj := (h.orig_ok i hi').2
    rw [hgi] at hj
    have hsym := sym2_eq_of_joins hj hjoin
    have hemem : es.getD i (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    have hlt := (h.edges_ok _ hemem).2.1
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have huvm : (u, v) ∈ es := by
        have : es.getD i (0, 0) = (u, v) := Prod.ext h1 h2
        exact this ▸ hemem
      exact hlast ((h.last_iff v hv huv).2 huvm)
    · wr_omega
  have hnd : (eid :: oe).Nodup := List.nodup_cons.2 ⟨hnotmem, h.orig_nodup⟩
  have hle := length_le_of_nodup hnd fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact heid
    · exact h.orig_lt x hx
  simp only [List.length_cons] at hle
  rw [h.len_eq]; wr_omega

theorem ShadowInv.step {G : Graph} (hG : G.IsValid) {u : ℕ} (_hu : u < G.n)
    {last : List ℕ} {es : List (ℕ × ℕ)} {oe : List ℕ}
    (h : ShadowInv G u last es oe) {inc : ℕ × ℕ} (hinc : inc ∈ incidences G u) :
    ShadowInv G u (shadowStep u (last, es, oe) inc).1
      (shadowStep u (last, es, oe) inc).2.1
      (shadowStep u (last, es, oe) inc).2.2 := by
  unfold shadowStep
  obtain ⟨heid, hjoin⟩ := mem_incidences_iff.1 hinc
  have hv : inc.1 < G.n := incNbrList_lt hG (by
    simp only [incNbrList, List.mem_map]; exact ⟨inc, hinc, rfl⟩)
  split_ifs with huv hlast
  · exact h
  · have hvL : inc.1 < last.length := h.last_len ▸ hv
    have hnot : (u, inc.1) ∉ es := fun hm => hlast ((h.last_iff inc.1 hv huv).2 hm)
    refine ⟨by simp [h.last_len], ?_, by simp [h.len_eq], ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      by_cases hwi : w = inc.1
      · subst hwi; rw [getD_set_self hvL]; right; exact le_rfl
      · rw [getD_set_ne hwi]; exact h.last_bound w hw
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h.edges_ok e he
      · simp only [List.mem_singleton] at he; subst he; exact ⟨le_rfl, huv, hv⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h.nodup_sym2, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy; subst hy; subst hxy
      simp only [List.mem_map] at hx
      obtain ⟨e, he, hsym⟩ := hx
      have hlt := (h.edges_ok e he).2.1
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot (by rw [← h1, ← h2]; exact he)
      · wr_omega
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getD_append _ _ _ _ (by rw [← h.len_eq]; exact hi),
            List.getD_append _ _ _ _ hi]
        exact h.orig_ok i hi
      · rw [List.getD_append_right _ _ _ _ (by rw [← h.len_eq]),
            ← h.len_eq, Nat.sub_self, List.getD_cons_zero,
            List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        exact ⟨heid, hjoin⟩
    · intro w hw huw
      by_cases hwi : w = inc.1
      · subst hwi
        rw [getD_set_self hvL]
        simp
      · rw [getD_set_ne hwi, h.last_iff w hw huw]
        simp [hwi]
    · intro a ha b hb hab
      rw [h.prev_complete a ha b hb hab]
      constructor
      · exact List.mem_append_left _
      · intro hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hm
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm; wr_omega
  · exact h

theorem shadowScanList_spec {G : Graph} (hG : G.IsValid) {u : ℕ} (hu : u < G.n)
    {incs : List (ℕ × ℕ)} (hincs : ∀ x ∈ incs, x ∈ incidences G u) :
    ∀ {last : List ℕ} {es : List (ℕ × ℕ)} {oe : List ℕ},
      ShadowInv G u last es oe →
      ShadowInv G u (shadowScanList u (last, es, oe) incs).1
        (shadowScanList u (last, es, oe) incs).2.1
        (shadowScanList u (last, es, oe) incs).2.2 ∧
      (∀ e ∈ es, e ∈ (shadowScanList u (last, es, oe) incs).2.1) ∧
      (∀ x ∈ incs, u < x.1 → (u, x.1) ∈ (shadowScanList u (last, es, oe) incs).2.1) := by
  induction incs with
  | nil =>
    intro last es oe h
    exact ⟨h, fun _ he => he, by simp⟩
  | cons inc rest ih =>
    intro last es oe h
    have hinc : inc ∈ incidences G u := hincs inc (by simp)
    have hrest : ∀ x ∈ rest, x ∈ incidences G u := fun x hx => hincs x (by simp [hx])
    have h1 := h.step hG hu hinc
    obtain ⟨h2, hmono, hall⟩ := ih hrest h1
    have hsc : shadowScanList u (last, es, oe) (inc :: rest) =
        shadowScanList u (shadowStep u (last, es, oe) inc) rest := rfl
    rw [hsc]
    have hstep_mono : ∀ e ∈ es, e ∈ (shadowStep u (last, es, oe) inc).2.1 := by
      intro e he
      unfold shadowStep
      split_ifs
      · exact he
      · exact List.mem_append_left _ he
      · exact he
    refine ⟨h2, fun e he => hmono e (hstep_mono e he), ?_⟩
    intro x hx hux
    rcases List.mem_cons.1 hx with rfl | hx
    · apply hmono
      unfold shadowStep
      rw [ite_pos' hux]
      split_ifs with hl
      · have hv : x.1 < G.n := incNbrList_lt hG (by
          simp only [incNbrList, List.mem_map]; exact ⟨x, hinc, rfl⟩)
        exact (h.last_iff x.1 hv hux).1 hl
      · simp
    · exact hall x hx hux

theorem shadowOuterInv_init (G : Graph) :
    ShadowOuterInv G 0 (List.replicate G.n G.n) [] [] := by
  refine ⟨Nat.zero_le _, by simp, ?_, rfl, by simp, List.nodup_nil, by simp, by simp⟩
  intro v hv
  left
  rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]

theorem ShadowOuterInv.to_inner {G : Graph} {u : ℕ} {last : List ℕ} {es : List (ℕ × ℕ)}
    {oe : List ℕ} (ho : ShadowOuterInv G u last es oe) (hu : u < G.n) :
    ShadowInv G u last es oe := by
  refine ⟨ho.last_len, fun v hv => (ho.last_bound v hv).imp id Nat.le_of_lt, ho.len_eq,
    fun e he => let ⟨h1, h2, h3⟩ := ho.edges_ok e he; ⟨Nat.le_of_lt h1, h2, h3⟩,
    ho.nodup_sym2, ho.orig_ok, ?_, ho.prev_complete⟩
  intro v hv huv
  constructor
  · intro hl
    rcases ho.last_bound v hv with h1 | h2 <;> wr_omega
  · intro hm
    have := (ho.edges_ok _ hm).1
    wr_omega

theorem ShadowOuterInv.step_outer {G : Graph} (hG : G.IsValid) {u : ℕ} {last : List ℕ}
    {es : List (ℕ × ℕ)} {oe : List ℕ} (ho : ShadowOuterInv G u last es oe) (hu : u < G.n) :
    ShadowOuterInv G (u + 1)
      (shadowScanList u (last, es, oe) (incidences G u)).1
      (shadowScanList u (last, es, oe) (incidences G u)).2.1
      (shadowScanList u (last, es, oe) (incidences G u)).2.2 := by
  obtain ⟨hi, -, hall⟩ := shadowScanList_spec hG hu (fun _ hx => hx) (ho.to_inner hu)
  refine ⟨by wr_omega, hi.last_len, fun v hv => (hi.last_bound v hv).imp id (by wr_omega),
    hi.len_eq, fun e he => let ⟨h1, h2, h3⟩ := hi.edges_ok e he; ⟨by wr_omega, h2, h3⟩,
    hi.nodup_sym2, hi.orig_ok, ?_⟩
  intro a ha b hb hab
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
  · exact hi.prev_complete a ha b hb hab
  · constructor
    · intro hadj
      have hmem : b ∈ incNbrList G a := (adj_iff_mem_incNbrList.1 hadj).2
      simp only [incNbrList, List.mem_map] at hmem
      obtain ⟨inc, hinc, rfl⟩ := hmem
      exact hall inc hinc hab
    · intro hm
      obtain ⟨i, hi', hie⟩ := List.getElem_of_mem hm
      have horig := hi.orig_ok i hi'
      rw [List.getD_eq_getElem _ _ hi', hie] at horig
      refine ⟨ne_of_lt hab,
        G.edges.getD ((shadowScanList a (last, es, oe) (incidences G a)).2.2.getD i 0) (0, 0),
        ?_, horig.2⟩
      rw [List.getD_eq_getElem _ _ horig.1]
      exact List.getElem_mem horig.1

theorem ShadowOuterInv.isSimpleShadow {G : Graph} (hG : G.IsValid) {last : List ℕ}
    {es : List (ℕ × ℕ)} {oe : List ℕ} (ho : ShadowOuterInv G G.n last es oe) :
    IsSimpleShadow G ⟨G.n, es⟩ oe ∧ (⟨G.n, es⟩ : Graph).m ≤ G.m := by
  have hi : ShadowInv G G.n last es oe :=
    ⟨ho.last_len, fun v hv => (ho.last_bound v hv).imp id Nat.le_of_lt, ho.len_eq,
      fun e he => let ⟨h1, h2, h3⟩ := ho.edges_ok e he; ⟨Nat.le_of_lt h1, h2, h3⟩,
      ho.nodup_sym2, ho.orig_ok,
      fun v hv hnv => by wr_omega, ho.prev_complete⟩
  have hvalid' : (⟨G.n, es⟩ : Graph).IsValid := fun e he =>
    let ⟨h1, h2, h3⟩ := ho.edges_ok e he; ⟨h1, h3⟩
  have hsimple : (⟨G.n, es⟩ : Graph).IsSimple :=
    ⟨hvalid', fun e he => ne_of_lt (ho.edges_ok e he).2.1, ho.nodup_sym2⟩
  have hadj : (⟨G.n, es⟩ : Graph).adj = G.adj := by
    ext a b
    constructor
    · rintro ⟨hne, e, he, hjoin⟩
      obtain ⟨i, hi', hie⟩ := List.getElem_of_mem he
      have horig := ho.orig_ok i hi'
      rw [List.getD_eq_getElem _ _ hi', hie] at horig
      refine ⟨hne, G.edges.getD (oe.getD i 0) (0, 0), ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ horig.1]; exact List.getElem_mem horig.1
      · rcases hjoin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact horig.2
        · exact Or.symm horig.2
    · intro hab
      have ha : a < G.n := incNbrList_lt hG (adj_iff_mem_incNbrList.1 hab.symm).2
      have hb : b < G.n := incNbrList_lt hG (adj_iff_mem_incNbrList.1 hab).2
      have hne : a ≠ b := hab.ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨hne, (a, b), (ho.prev_complete a ha b hb hlt).1 hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne, (b, a), (ho.prev_complete b hb a ha hgt).1 hab.symm, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨⟨rfl, hsimple, hadj, ho.len_eq.symm, hi.orig_nodup, ho.orig_ok⟩, hi.length_le⟩

/-! ### Scanning one vertex's incidences -/

/-- Scan all incidences of vertex `u` in `incAssn o nb eb G`: emit each edge `(u, v)` with `u < v`
not yet seen for `u` (checked via `last[v] == u`) into `h + 2` and `oe`. Returns the new `me`. -/
wram_def shadowScan (o, nb, eb, h, oe, last, u, me) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    v := mem[nb + j]
    if u < v {
      if mem[last + v] == u {
        skip
      } else {
        mem[last + v] := u
        eid := mem[eb + j]
        mem[h + 1 + 1 + me + me] := u
        mem[h + 1 + 1 + me + me + 1] := v
        mem[oe + me] := eid
        me := me + 1
      }
    }
  }
  return me
}

/-- Specification of `shadowScan`: runs `shadowScanList u (lastL, es, oeL) (incidences G u)`. -/
def shadowScanSpec : Spec (Graph × List ℕ × List (ℕ × ℕ) × List ℕ × ℕ) where
  pre := fun (G, lastL, es, oeL, u) args => ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (h : ℕ) (oe : ℕ) (last : ℕ),
    ⌜args = [o, nb, eb, h, oe, last, u, es.length] ∧ G.IsValid ∧ u < G.n ∧
      ShadowInv G u lastL es oeL⌝ *
      incAssn o nb eb G *
      Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells es)) *
      Assn.list oe (padList G.m oeL) *
      Assn.list last lastL
  post := fun (G, lastL, es, oeL, u) args ret =>
    ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (h : ℕ) (oe : ℕ) (last : ℕ),
    ⌜args = [o, nb, eb, h, oe, last, u, es.length] ∧
      ret = (shadowScanList u (lastL, es, oeL) (incidences G u)).2.1.length⌝ *
      incAssn o nb eb G *
      Assn.list (h + 1 + 1)
        (padList (G.m + G.m) (edgeCells (shadowScanList u (lastL, es, oeL) (incidences G u)).2.1)) *
      Assn.list oe (padList G.m (shadowScanList u (lastL, es, oeL) (incidences G u)).2.2) *
      Assn.list last (shadowScanList u (lastL, es, oeL) (incidences G u)).1

theorem shadowScan_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some shadowScan) :
    Meets w p f (shadowScanSpec.withCost fun x _ => 90 * (incidences x.1 x.2.2.2.2).length + 35) := by
  sep_enter ⟨G, lastL, es, oeL, u⟩ with hvalid hu hinv0
  sep_apply incAssn_eq_lists o nb eb G
  have hlo := length_offsets G.n (incNbrList G)
  have hdeg : (incNbrList G u).length = (incidences G u).length := length_incNbrList G u
  have hO0 : (offsets G.n (incNbrList G))[u]'(by wr_omega) = start (incNbrList G) u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets G.n (incNbrList G))[u + 1]'(by wr_omega) =
      start (incNbrList G) u + (incidences G u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ, hdeg]
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : shadowScanList u (lastL, es, oeL)
      ((incidences G u).take (start (incNbrList G) u - start (incNbrList G) u)) =
      (lastL, es, oeL) := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells S.2.1))) hS0).symm
  sep_apply (congrArg (fun S => Assn.list oe (padList G.m S.2.2)) hS0).symm
  sep_apply (congrArg (fun S => Assn.list last S.1) hS0).symm
  have hS0' : es.length = (shadowScanList u (lastL, es, oeL)
      ((incidences G u).take (start (incNbrList G) u - start (incNbrList G) u))).2.1.length := by
    rw [hS0]
  rw [hS0']
  sep_for (fun j (t : ℕ × ℕ) =>
    ⟨[o, nb, eb, h, oe, last, u,
      (shadowScanList u (lastL, es, oeL) ((incidences G u).take (j - start (incNbrList G) u))).2.1.length,
      start (incNbrList G) u, start (incNbrList G) u + (incidences G u).length, j, t.1, t.2],
      start (incNbrList G) u ≤ j,
      80 * (start (incNbrList G) u + (incidences G u).length - j) + 5,
      [Assn.list o (offsets G.n (incNbrList G)),
       Assn.list nb (targets G.n (incNbrList G)),
       Assn.list eb (targets G.n (incEidList G)),
       Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells
         (shadowScanList u (lastL, es, oeL) ((incidences G u).take (j - start (incNbrList G) u))).2.1)),
       Assn.list oe (padList G.m
         (shadowScanList u (lastL, es, oeL) ((incidences G u).take (j - start (incNbrList G) u))).2.2),
       Assn.list last
         (shadowScanList u (lastL, es, oeL) ((incidences G u).take (j - start (incNbrList G) u))).1]⟩)
    with ⟨v_t, eid_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start (incNbrList G) u + r := ⟨j - start (incNbrList G) u, by wr_omega⟩
    have hr : r < (incidences G u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbrList G) u + r + 1 - start (incNbrList G) u = r + 1 by wr_omega,
      shadowScanList_take_succ u _ hr]
    have hsub : ∀ x ∈ (incidences G u).take r, x ∈ incidences G u :=
      fun x hx => List.mem_of_mem_take hx
    have hinvS := (shadowScanList_spec hvalid hu hsub hinv0).1
    generalize shadowScanList u (lastL, es, oeL) ((incidences G u).take r) = S at hinvS ⊢
    obtain ⟨last', es', oe'⟩ := S
    simp only at hinvS ⊢
    have hlnb : (targets G.n (incNbrList G)).length = start (incNbrList G) G.n := length_targets _ _
    have hleb : (targets G.n (incEidList G)).length = start (incNbrList G) G.n := by
      rw [length_targets, start_incEidList_eq]
    have hsu := start_succ (incNbrList G) u
    have hsn := start_mono (incNbrList G) (show u + 1 ≤ G.n by wr_omega)
    have hNB : (targets G.n (incNbrList G))[start (incNbrList G) u + r]'(by wr_omega) =
        ((incidences G u).getD r (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu (by rw [hdeg]; exact hr),
        incNbrList, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map,
        ← List.getD_eq_getElem _ (0, 0) hr]
    have hEB : (targets G.n (incEidList G))[start (incNbrList G) u + r]'(by wr_omega) =
        ((incidences G u).getD r (0, 0)).2 := by
      rw [← List.getD_eq_getElem _ 0, ← start_incEidList_eq G u,
        targets_getD hu (by rw [length_incEidList]; exact hr),
        incEidList, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map,
        ← List.getD_eq_getElem _ (0, 0) hr]
    have hincMem : (incidences G u).getD r (0, 0) ∈ incidences G u := by
      rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    obtain ⟨heid_lt, hjoin⟩ := mem_incidences_iff.1 hincMem
    have hv_lt : ((incidences G u).getD r (0, 0)).1 < G.n := incNbrList_lt hvalid (by
      simp only [incNbrList, List.mem_map]; exact ⟨_, hincMem, rfl⟩)
    have hlast_len := hinvS.last_len
    have hlen_eq := hinvS.len_eq
    have hlen_le := hinvS.length_le
    have hpadE : (padList (G.m + G.m) (edgeCells es')).length = G.m + G.m :=
      length_padList (by rw [length_edgeCells]; wr_omega)
    have hpadOE : (padList G.m oe').length = G.m := length_padList (by wr_omega)
    sep_step -- v := mem[nb + j]
    rw [hNB] at hv; subst hv
    have hgetL : last'[((incidences G u).getD r (0, 0)).1]'(by wr_omega) =
        last'.getD ((incidences G u).getD r (0, 0)).1 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if u < v
    · sep_step -- if mem[last + v] == u
      · have hl_eq : last'.getD ((incidences G u).getD r (0, 0)).1 0 = u := hgetL ▸ hcond_1
        unfold shadowStep
        rw [ite_pos' hcond, ite_pos' hl_eq]
        sep_run
      · have hl_ne : last'.getD ((incidences G u).getD r (0, 0)).1 0 ≠ u := hgetL ▸ hcond_1
        have hlt_m : es'.length < G.m := hinvS.length_lt_of_new hv_lt hcond hl_ne heid_lt hjoin
        unfold shadowStep
        rw [ite_pos' hcond, ite_neg' hl_ne]
        sep_step -- mem[last + v] := u
        sep_step -- eid := mem[eb + j]
        rw [hEB] at heid; subst heid
        sep_step -- mem[h + 2 + me + me] := u
        sep_step -- mem[h + 2 + me + me + 1] := v
        rw [padList_set_two hlt_m u ((incidences G u).getD r (0, 0)).1]
        have hset_oe : (padList G.m oe').set es'.length ((incidences G u).getD r (0, 0)).2 =
            padList G.m (oe' ++ [((incidences G u).getD r (0, 0)).2]) := by
          rw [hlen_eq, padList_set_append (by wr_omega)]
        sep_step -- mem[oe + me] := eid
        rw [hset_oe]
        have hpadE' : (padList (G.m + G.m)
            (edgeCells (es' ++ [(u, ((incidences G u).getD r (0, 0)).1)]))).length = G.m + G.m :=
          length_padList (by rw [length_edgeCells]; simp; wr_omega)
        sep_run
    · unfold shadowStep
      rw [ite_neg' (by wr_omega)]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [incAssn_eq_lists o nb eb G]
    sep_entail

/-! ### The simple-shadow procedure -/

/-- Build the simple shadow of `G` from its incidence arrays `incAssn o nb eb G`, allocating
`2 + 3 * m + n` cells from `h`, and return the new heap pointer. -/
wram_def simpleShadow (scanP : ℕ) (o, nb, eb, n, m, h) {
  m2 := m + m
  oe := h + 1 + 1 + m2
  last := oe + m
  for i in 0 .. n {
    mem[last + i] := n
  }
  mem[h] := n
  me := 0
  u := 0
  while u < n {
    me := scanP(o, nb, eb, h, oe, last, u, me)
    u := u + 1
  }
  mem[h + 1] := me
  return last + n
}

/-- Specification of `simpleShadow`: from `incAssn o nb eb G` and `2 + 3 * G.m + G.n + r` tank
cells at `h`, produces `simpleShadowAssn h G` and returns `h + 2 + 3 * G.m + G.n`. -/
def simpleShadowSpec (w : ℕ) : Spec (Graph × ℕ) where
  pre := fun (G, r) args => ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (h : ℕ),
    ⌜args = [o, nb, eb, G.n, G.m, h] ∧ G.IsValid ∧
      h + 1 + 1 + (G.m + G.m) + G.m + G.n < 2 ^ w⌝ *
      incAssn o nb eb G * Assn.tank h (1 + 1 + (G.m + G.m) + G.m + G.n + r)
  post := fun (G, r) args ret => ⨆ (o : ℕ) (nb : ℕ) (eb : ℕ) (h : ℕ),
    ⌜args = [o, nb, eb, G.n, G.m, h] ∧
      ret = h + 1 + 1 + (G.m + G.m) + G.m + G.n⌝ *
      incAssn o nb eb G * simpleShadowAssn h G *
      Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.n)) r

/-- Explicit step bound of `simpleShadow`. -/
def simpleShadowCost (n m : ℕ) : ℕ := 95 * n + 180 * m + 95

theorem simpleShadow_meets {w : ℕ} {p : Program} {f scanP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (simpleShadow scanP))
    (hscan : Meets w p scanP (shadowScanSpec.withCost fun x _ =>
      90 * (incidences x.1 x.2.2.2.2).length + 35)) :
    Meets w p f ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m) := by
  sep_enter ⟨G, r⟩ with hvalid hfit
  sep_apply Assn.tank_take h (1 + 1 + (G.m + G.m) + G.m + G.n) r
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m) + G.m) G.n
  sep_apply list_replicate_split h (1 + 1 + (G.m + G.m)) G.m
  sep_apply list_replicate_split h (1 + 1) (G.m + G.m)
  sep_apply list_replicate_split h 1 1
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 h
  sep_apply hrep1 (h + 1)
  sep_apply (congrArg (Assn.list (h + 1 + 1)) (padList_nil (G.m + G.m))).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m))) (padList_nil G.m)).symm
  sep_apply (congrArg (Assn.list (h + 1 + 1 + (G.m + G.m) + G.m)) (fillD_zero G.n)).symm
  have hstart : start (incNbrList G) G.n = G.m + G.m := start_incNbrList_eq hvalid
  have hf0 := length_fillD G.n 0
  sep_run
  -- Loop 1: initialize last[0 .. n - 1] := n
  sep_for fun i =>
    ⟨[o, nb, eb, G.n, G.m, h, G.m + G.m, h + 1 + 1 + (G.m + G.m),
      h + 1 + 1 + (G.m + G.m) + G.m, i, 0, 0],
      i ≤ G.n ∧ (fillD G.n i).length = G.n,
      20 * (G.n - i) + (65 * G.n + 90 * start (incNbrList G) G.n + 50),
      [incAssn o nb eb G, h ↦ 0, h + 1 ↦ 0,
       Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells [])),
       Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m []),
       Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) (fillD G.n i),
       Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.n)) r]⟩
  · sep_run
    · exact fillD_succ G.n i
    · exact length_fillD G.n _
  · clear hinv hinv_1
    have hfill_eq : fillD G.n G.n = List.replicate G.n G.n := by
      refine List.ext_getElem (by simp [fillD]) fun v hv _ => ?_
      simp only [length_fillD] at hv
      simp only [fillD, List.getElem_map, List.getElem_range, List.getElem_replicate, ite_pos' hv]
    rw [hfill_eq]
    sep_step -- mem[h] := n
    sep_step -- me := 0
    sep_step -- u := 0
    have hinit := shadowOuterInv_init G
    -- Loop 2: scan each vertex u = 0 .. n - 1
    sep_while (fun (st : ℕ × List ℕ × List (ℕ × ℕ) × List ℕ) =>
      (⟨[o, nb, eb, G.n, G.m, h, G.m + G.m, h + 1 + 1 + (G.m + G.m),
        h + 1 + 1 + (G.m + G.m) + G.m, G.n, st.2.2.1.length, st.1],
        ShadowOuterInv G st.1 st.2.1 st.2.2.1 st.2.2.2,
        60 * (G.n - st.1) + 90 * (start (incNbrList G) G.n - start (incNbrList G) st.1) + 25,
        [incAssn o nb eb G, h ↦ G.n, h + 1 ↦ 0,
         Assn.list (h + 1 + 1) (padList (G.m + G.m) (edgeCells st.2.2.1)),
         Assn.list (h + 1 + 1 + (G.m + G.m)) (padList G.m st.2.2.2),
         Assn.list (h + 1 + 1 + (G.m + G.m) + G.m) st.2.1,
         Assn.tank (h + (1 + 1 + (G.m + G.m) + G.m + G.n)) r]⟩ : SInv))
      (fun st => G.n - st.1) from (0, List.replicate G.n G.n, [], []) with ⟨u, lastL, es, oeL⟩
    · have hinner := hinv.to_inner hcond
      have hnext := hinv.step_outer hvalid hcond
      have hsucc := start_succ (incNbrList G) u
      have hdeg := length_incNbrList G u
      have hmono := start_mono (incNbrList G) (show u + 1 ≤ G.n by wr_omega)
      sep_step -- me := scanP(...)
      sep_step -- u := u + 1
    · obtain rfl : u = G.n := by have := hinv.k_le; wr_omega
      obtain ⟨hshadow, hm_le⟩ := hinv.isSimpleShadow hvalid
      sep_step -- mem[h + 1] := me
      have hm_eq : es.length = ({ n := G.n, edges := es } : Graph).m := rfl
      rw [hm_eq]
      sep_apply simpleShadowAssn_intro (h := h) (G' := ⟨G.n, es⟩) (origE := oeL) (last := lastL)
        hshadow hm_le hinv.last_len
      sep_run
  · rw [hstart, simpleShadowCost]; push_cast; wr_omega

/-! ### The module -/

/-- The simple-shadow module: `shadowScan` and `simpleShadow`. -/
def simpleShadowMod : Module String :=
  ⟨[("shadowScan", fun _ => shadowScan),
    ("simpleShadow", fun idx => simpleShadow (idx "shadowScan"))]⟩

theorem simpleShadowMod_noRand : simpleShadowMod.NoRand := by
  unfold simpleShadowMod; wram_no_rand

end MinorDecomp.Wram
