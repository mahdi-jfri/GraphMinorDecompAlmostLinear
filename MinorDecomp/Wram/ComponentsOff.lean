module

public import MinorDecomp.Wram.Components
public import MinorDecomp.Wram.Induced
import MinorDecomp.Wram.FastArithHook

/-!
# Components off a marked set

This file implements and verifies linear-time component labeling of `G - X` together with
deduplicated neighbour lists `N_G(C) ⊆ X` for every component `C` of `G - X` (the step of `Grow`
and torso constructions in Section 2).

Given `Assn.adj o nb G.n (incNbrList G)` and a mark array `M` at `mx` defining
`X = markSet M = {v < G.n | M[v] ≠ 0}`, `compOff` allocates `4 * G.n + 2 * G.m + 2` cells from
the tank at `h`:
* `h`: component labels `L` (`G.n` cells; `G.n` for vertices in `X`, and `0, …, c - 1` for
  components of `G - X` in first-vertex order);
* `h + G.n`: neighbour offsets `offsets c N` (in `G.n + 1` cells);
* `h + 2 * G.n + 1`: neighbour targets `targets c N` (in `2 * G.m` cells);
* `2 * G.n + 1` scratch cells (BFS queue, timestamp array `seen`, and 1-word counter cell `np`).

Deduplication of `N_G(C_k)` uses an `O(n)` timestamp array `seen` initialized once to `n` and
marked with `c` on component `c`, avoiding clearing between components. Total running time is
`O(G.n + G.m + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Wram

/-! ### Specification of components off a set -/

/-- The set of vertices `< M.length` marked by a nonzero entry in `M`. -/
def markSet (M : List ℕ) : Set ℕ :=
  {v | v < M.length ∧ M.getD v 0 ≠ 0}

/-- `L` and `N` describe the components of `G - X` and their neighbourhoods in `X`:
* `L.length = G.n`, `c ≤ G.n`, vertices in `X` get label `G.n`, vertices outside `X` get label `< c`;
* two vertices outside `X` get the same label iff they are reachable in
  `G.adj.induce {w | w < G.n ∧ w ∉ X}`;
* labels `0, …, c - 1` appear in first-vertex order;
* for each `k < c`, `N k` lists without repetition the neighbours of component `k` in `X`. -/
def IsCompOff (G : Graph) (X : Set ℕ) (c : ℕ) (L : List ℕ) (N : ℕ → List ℕ) : Prop :=
  L.length = G.n ∧
  c ≤ G.n ∧
  (∀ u < G.n, u ∈ X → L.getD u 0 = G.n) ∧
  (∀ u < G.n, u ∉ X → L.getD u 0 < c) ∧
  (∀ u (hu : u < G.n) (huX : u ∉ X) v (hv : v < G.n) (hvX : v ∉ X),
    L.getD u 0 = L.getD v 0 ↔
      (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ X}).Reachable ⟨u, hu, huX⟩ ⟨v, hv, hvX⟩) ∧
  (∀ k < c, ∃ u < G.n, u ∉ X ∧ L.getD u 0 = k) ∧
  (∀ u < G.n, u ∉ X → ∀ k < L.getD u 0, ∃ v < u, v ∉ X ∧ L.getD v 0 = k) ∧
  (∀ k < c, (N k).Nodup ∧
    ∀ x, x ∈ N k ↔ x < G.n ∧ x ∈ X ∧ ∃ u < G.n, u ∉ X ∧ L.getD u 0 = k ∧ G.adj.Adj u x)

/-- Memory assertion for the output of `compOff` at `h`:
* `L` at `h`;
* `Assn.adj (h + G.n) (h + G.n + G.n + 1) c N` (offsets and neighbour lists for each component);
* unused tail blocks of `noff` and `nlist`. -/
def compOffAssn (h : ℕ) (G : Graph) (X : Set ℕ) (c : ℕ) : Assn :=
  ⨆ (L : List ℕ) (N : ℕ → List ℕ),
    ⌜IsCompOff G X c L N ∧ start N c ≤ G.m + G.m⌝ *
    Assn.list h L *
    Assn.adj (h + G.n) (h + G.n + G.n + 1) c N *
    Assn.block (h + G.n + (c + 1)) (G.n - c) *
    Assn.block (h + G.n + G.n + 1 + start N c) (G.m + G.m - start N c)

theorem compOffAssn_intro {h : ℕ} {G : Graph} {X : Set ℕ} {c : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} (hO : IsCompOff G X c L N) (hstart : start N c ≤ G.m + G.m) :
    Assn.list h L *
      Assn.list (h + G.n) (padList (G.n + 1) (offsets c N)) *
      Assn.list (h + G.n + G.n + 1) (padList (G.m + G.m) (targets c N)) ≤
    compOffAssn h G X c * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of L (Assn.le_iSup_of N le_rfl))
  rw [Assn.pure_of_holds ⟨hO, hstart⟩, one_mul]
  have hc : c ≤ G.n := hO.2.1
  have h1 := list_padList_le (h + G.n) (G.n + 1) (xs := offsets c N)
    (by rw [length_offsets]; wr_omega)
  rw [length_offsets, show G.n + 1 - (c + 1) = G.n - c by wr_omega] at h1
  have h2 := list_padList_le (h + G.n + G.n + 1) (G.m + G.m) (xs := targets c N)
    (by rw [length_targets]; exact hstart)
  rw [length_targets] at h2
  have hle : Assn.list h L *
      Assn.list (h + G.n) (padList (G.n + 1) (offsets c N)) *
      Assn.list (h + G.n + G.n + 1) (padList (G.m + G.m) (targets c N)) ≤
      Assn.list h L *
      (Assn.list (h + G.n) (offsets c N) * Assn.block (h + G.n + (c + 1)) (G.n - c)) *
      (Assn.list (h + G.n + G.n + 1) (targets c N) *
        Assn.block (h + G.n + G.n + 1 + start N c) (G.m + G.m - start N c)) := by
    apply Assn.mul_le_mul_of_le
    · exact Assn.mul_le_mul_of_le le_rfl h1
    · exact h2
  refine le_trans hle (le_of_eq ?_)
  rw [← adj_eq]
  ac_rfl

/-! ### Connectivity in `G - X` -/

theorem induce_reachable_of_mem_incNbrList {G : Graph} {X : Set ℕ} {u v : ℕ}
    (hu : u < G.n) (huX : u ∉ X) (hv : v < G.n) (hvX : v ∉ X) (hmem : v ∈ incNbrList G u) :
    (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ X}).Reachable ⟨u, hu, huX⟩ ⟨v, hv, hvX⟩ := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (adj_iff_mem_incNbrList.2 ⟨huv, hmem⟩)

theorem eq_of_closed_of_induce_reachable {G : Graph} {X : Set ℕ} {L : List ℕ}
    (hclosed : ∀ u < G.n, u ∉ X → ∀ v ∈ incNbrList G u, v ∉ X → L.getD v 0 = L.getD u 0)
    {u : ℕ} (hu : u < G.n) (huX : u ∉ X) {v : ℕ} (hv : v < G.n) (hvX : v ∉ X)
    (hr : (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ X}).Reachable ⟨u, hu, huX⟩ ⟨v, hv, hvX⟩) :
    L.getD u 0 = L.getD v 0 := by
  obtain ⟨p⟩ := hr
  generalize ha : (⟨u, hu, huX⟩ : {w : ℕ | w < G.n ∧ w ∉ X}) = a at p
  generalize hb : (⟨v, hv, hvX⟩ : {w : ℕ | w < G.n ∧ w ∉ X}) = b at p
  have hu' : u = a.1 := congrArg Subtype.val ha
  have hv' : v = b.1 := congrArg Subtype.val hb
  rw [hu', hv']
  clear ha hb hu' hv' hu huX hv hvX u v
  induction p with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hmem : y.1 ∈ incNbrList G x.1 := (adj_iff_mem_incNbrList.1 hxy).2
    have heq : L.getD y.1 0 = L.getD x.1 0 := hclosed x.1 x.2.1 x.2.2 y.1 hmem y.2.2
    rw [← heq]
    exact ih

/-! ### Pure step and scan for components off `X` -/

/-- State during `compOffScan`: `(L, Qs, seen, curN)`. -/
abbrev OffState := List ℕ × List ℕ × List ℕ × List ℕ

/-- Process one neighbour `v` during component `c`'s scan off `M`. -/
def offRelax (n : ℕ) (M : List ℕ) (c : ℕ) (st : OffState) (v : ℕ) : OffState :=
  let (L, Qs, seen, curN) := st
  if M.getD v 0 ≠ 0 then
    if seen.getD v 0 = c then st
    else (L, Qs, seen.set v c, curN ++ [v])
  else
    if L.getD v 0 = n then (L.set v c, Qs ++ [v], seen, curN)
    else st

/-- Process a list of neighbours `vs` during component `c`'s scan off `M`. -/
def offScan (n : ℕ) (M : List ℕ) (c : ℕ) (st : OffState) (vs : List ℕ) : OffState :=
  vs.foldl (offRelax n M c) st

theorem offScan_take_succ (n : ℕ) (M : List ℕ) (c : ℕ) (st : OffState) {vs : List ℕ} {r : ℕ}
    (hr : r < vs.length) :
    offScan n M c st (vs.take (r + 1)) =
      offRelax n M c (offScan n M c st (vs.take r)) (vs.getD r 0) := by
  simp only [offScan, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]

/-- Validity of `OffState` during component `c` off `M`. -/
structure OffGood (n : ℕ) (M : List ℕ) (c : ℕ) (st : OffState) : Prop where
  good : Good n st.1 st.2.1
  no_mark : ∀ x ∈ st.2.1, M.getD x 0 = 0
  seen_len : st.2.2.1.length = n
  seen_bound : ∀ v < n, st.2.2.1.getD v 0 = n ∨ st.2.2.1.getD v 0 ≤ c
  curN_nodup : st.2.2.2.Nodup
  curN_ok : ∀ x ∈ st.2.2.2, x < n ∧ M.getD x 0 ≠ 0
  seen_iff : ∀ v < n, M.getD v 0 ≠ 0 → (st.2.2.1.getD v 0 = c ↔ v ∈ st.2.2.2)

theorem OffGood.relax {n : ℕ} {M : List ℕ} {c : ℕ} {st : OffState}
    (hg : OffGood n M c st) (hc : c ≤ st.2.1.length) {v : ℕ} (hv : v < n) :
    OffGood n M c (offRelax n M c st v) ∧
    (offRelax n M c st v).2.2.2.length ≤ st.2.2.2.length + 1 := by
  rcases st with ⟨L, Qs, seen, curN⟩
  dsimp only [offRelax]
  split_ifs with hM hseen hL
  · exact ⟨hg, Nat.le_succ _⟩
  · have hvS : v < seen.length := hg.seen_len ▸ hv
    have hnot : v ∉ curN := fun hm => hseen ((hg.seen_iff v hv hM).2 hm)
    refine ⟨⟨hg.good, hg.no_mark, by rw [List.length_set]; exact hg.seen_len, ?_, ?_, ?_, ?_⟩, by simp⟩
    · intro w hw
      by_cases hvw : w = v
      · subst hvw; rw [getD_set_self hvS]; right; exact le_rfl
      · rw [getD_set_ne hvw]; exact hg.seen_bound w hw
    · rw [List.nodup_append]
      exact ⟨hg.curN_nodup, List.nodup_singleton v, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hg.curN_ok x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hv, hM⟩
    · intro w hw hwM
      by_cases hvw : w = v
      · subst hvw; rw [getD_set_self hvS]; simp
      · rw [getD_set_ne hvw, hg.seen_iff w hw hwM]; simp [hvw]
  · have hg' : Good n (L.set v c) (Qs ++ [v]) := by
      have := hg.good.relax hc hv
      rwa [relax_pos hL] at this
    refine ⟨⟨hg', ?_, hg.seen_len, hg.seen_bound, hg.curN_nodup, hg.curN_ok, hg.seen_iff⟩,
      Nat.le_succ _⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hg.no_mark x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact not_not.1 hM
  · exact ⟨hg, Nat.le_succ _⟩

theorem offScan_spec {n : ℕ} {M : List ℕ} {c : ℕ} {vs : List ℕ} (hvs : ∀ v ∈ vs, v < n) :
    ∀ {st : OffState}, OffGood n M c st → c ≤ st.2.1.length →
      OffGood n M c (offScan n M c st vs) ∧
      (offScan n M c st vs).2.2.2.length ≤ st.2.2.2.length + vs.length ∧
      (∃ newQ, (offScan n M c st vs).2.1 = st.2.1 ++ newQ ∧
        (∀ x ∈ newQ, x ∈ vs ∧ x ∉ st.2.1 ∧ M.getD x 0 = 0) ∧
        (∀ x ∈ newQ, (offScan n M c st vs).1.getD x 0 = c) ∧
        (∀ x, x ∉ newQ → (offScan n M c st vs).1.getD x 0 = st.1.getD x 0)) ∧
      (∃ newN, (offScan n M c st vs).2.2.2 = st.2.2.2 ++ newN ∧
        (∀ x ∈ newN, x ∈ vs ∧ M.getD x 0 ≠ 0)) ∧
      (∀ y ∈ vs, M.getD y 0 = 0 → y ∈ (offScan n M c st vs).2.1) ∧
      (∀ y ∈ vs, M.getD y 0 ≠ 0 → y ∈ (offScan n M c st vs).2.2.2) := by
  induction vs with
  | nil =>
    intro st hg _
    exact ⟨hg, by simp [offScan], ⟨[], by simp [offScan], by simp, by simp, fun _ _ => rfl⟩,
      ⟨[], by simp [offScan], by simp⟩, by simp, by simp⟩
  | cons v rest ih =>
    intro st hg hc
    rcases st with ⟨L, Qs, seen, curN⟩
    have hv : v < n := hvs v (by simp)
    have hrest : ∀ y ∈ rest, y < n := fun y hy => hvs y (by simp [hy])
    obtain ⟨hg1, hlen1⟩ := hg.relax hc hv
    have hc1 : c ≤ (offRelax n M c (L, Qs, seen, curN) v).2.1.length := by
      dsimp only at hc; dsimp only [offRelax]; split_ifs <;> simp <;> wr_omega
    obtain ⟨hg2, hlen2, ⟨newQ, hnewQ, hnewQG, hnewQL, holdL⟩,
      ⟨newN, hnewN, hnewNG⟩, hallQ, hallN⟩ := ih hrest hg1 hc1
    have hsc : offScan n M c (L, Qs, seen, curN) (v :: rest) =
        offScan n M c (offRelax n M c (L, Qs, seen, curN) v) rest := rfl
    rw [hsc]
    refine ⟨hg2, by dsimp only at hlen1 ⊢; simp only [List.length_cons]; wr_omega, ?_, ?_, ?_, ?_⟩
    · dsimp only [offRelax] at hnewQ hnewQG hnewQL holdL ⊢
      split_ifs at hnewQ hnewQG hnewQL holdL ⊢ with hM hseen hL
      · exact ⟨newQ, hnewQ, fun x hx => ⟨by simp [(hnewQG x hx).1], (hnewQG x hx).2⟩, hnewQL, holdL⟩
      · exact ⟨newQ, hnewQ, fun x hx => ⟨by simp [(hnewQG x hx).1], (hnewQG x hx).2⟩, hnewQL, holdL⟩
      · have hnot : v ∉ Qs := fun h => (hg.good.mem_iff v hv).1 h hL
        have hvL : v < L.length := hg.good.length ▸ hv
        refine ⟨v :: newQ, by simp [hnewQ], ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨by simp, hnot, not_not.1 hM⟩
          · obtain ⟨h1, h2, h3⟩ := hnewQG x hx
            exact ⟨by simp [h1], fun h => h2 (List.mem_append_left _ h), h3⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · have : x ∉ newQ := fun h => (hnewQG x h).2.1 (by simp)
            rw [holdL x this, getD_set_self hvL]
          · exact hnewQL x hx
        · intro x hx
          simp only [List.mem_cons, not_or] at hx
          rw [holdL x hx.2, getD_set_ne hx.1]
      · exact ⟨newQ, hnewQ, fun x hx => ⟨by simp [(hnewQG x hx).1], (hnewQG x hx).2⟩, hnewQL, holdL⟩
    · dsimp only [offRelax] at hnewN ⊢
      split_ifs at hnewN ⊢ with hM hseen hL
      · exact ⟨newN, hnewN, fun x hx => ⟨by simp [(hnewNG x hx).1], (hnewNG x hx).2⟩⟩
      · refine ⟨v :: newN, by simp [hnewN], ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by simp, hM⟩
        · exact ⟨by simp [(hnewNG x hx).1], (hnewNG x hx).2⟩
      · exact ⟨newN, hnewN, fun x hx => ⟨by simp [(hnewNG x hx).1], (hnewNG x hx).2⟩⟩
      · exact ⟨newN, hnewN, fun x hx => ⟨by simp [(hnewNG x hx).1], (hnewNG x hx).2⟩⟩
    · intro y hy hyM
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hnewQ]
        apply List.mem_append_left
        unfold offRelax; simp only [hyM, ne_eq, not_true_eq_false, ↓reduceIte]
        split_ifs with hL
        · simp
        · exact (hg.good.mem_iff y hv).2 hL
      · exact hallQ y hy hyM
    · intro y hy hyM
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hnewN]
        apply List.mem_append_left
        unfold offRelax; simp only [hyM, ne_eq, not_false_eq_true, ↓reduceIte]
        split_ifs with hseen
        · exact (hg.seen_iff y hv hyM).1 hseen
        · simp
      · exact hallN y hy hyM

/-! ### Scanning one vertex's neighbours off `X` -/

/-- Scan the neighbours of `u` off `M` (at `mx`): unvisited unmarked neighbours get label `c` and
join the queue `q`; marked neighbours not yet stamped `c` in `seen` are stamped and appended to
`nlist` (updating the counter at `np`). Returns the updated queue tail `tl`. -/
wram_def compOffScan (o, nb, n, mx, h, q, seen, nlist, np, u, c, tl) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    v := mem[nb + j]
    if mem[mx + v] {
      if mem[seen + v] == c {
        skip
      } else {
        mem[seen + v] := c
        nt := mem[np]
        mem[nlist + nt] := v
        mem[np] := nt + 1
      }
    } else {
      if mem[h + v] == n {
        mem[h + v] := c
        mem[q + tl] := v
        tl := tl + 1
      }
    }
  }
  return tl
}

/-- Specification of `compOffScan`. `prevN` is the prefix already written to `nlist` by earlier
components (`prevN.length + curN.length + (G u).length ≤ cap`). -/
def compOffScanSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × OffState × ℕ × ℕ) where
  pre := fun (n, cap, G, M, prevN, st, u, c) args =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (q : ℕ) (seen : ℕ) (nlist : ℕ) (np : ℕ),
    ⌜args = [o, nb, n, mx, h, q, seen, nlist, np, u, c, st.2.1.length] ∧
      u < n ∧ M.length = n ∧ (∀ x < n, ∀ v ∈ G x, v < n) ∧
      OffGood n M c st ∧ c ≤ st.2.1.length ∧
      prevN.length + st.2.2.2.length + (G u).length ≤ cap ∧ cap < 2 ^ w⌝ *
      Assn.adj o nb n G *
      Assn.list mx M *
      Assn.list h st.1 *
      Assn.list q (qcells n st.2.1) *
      Assn.list seen st.2.2.1 *
      Assn.list nlist (padList cap (prevN ++ st.2.2.2)) *
      (np ↦ (prevN.length + st.2.2.2.length))
  post := fun (n, cap, G, M, prevN, st, u, c) args ret =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (q : ℕ) (seen : ℕ) (nlist : ℕ) (np : ℕ),
    ⌜args = [o, nb, n, mx, h, q, seen, nlist, np, u, c, st.2.1.length] ∧
      ret = (offScan n M c st (G u)).2.1.length⌝ *
      Assn.adj o nb n G *
      Assn.list mx M *
      Assn.list h (offScan n M c st (G u)).1 *
      Assn.list q (qcells n (offScan n M c st (G u)).2.1) *
      Assn.list seen (offScan n M c st (G u)).2.2.1 *
      Assn.list nlist (padList cap (prevN ++ (offScan n M c st (G u)).2.2.2)) *
      (np ↦ (prevN.length + (offScan n M c st (G u)).2.2.2.length))

theorem compOffScan_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some compOffScan) :
    Meets w p f ((compOffScanSpec w).withCost fun x _ => 75 * (x.2.2.1 x.2.2.2.2.2.2.1).length + 35) := by
  sep_enter ⟨n, cap, G, M, prevN, st, u, c⟩ with hu hMlen hG hgood hc hcap hcap_fit
  sep_apply (adj_eq o nb n G).symm
  have hlo := length_offsets n G
  have hO0 : (offsets n G)[u]'(by wr_omega) = start G u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega)]
  have hO1 : (offsets n G)[u + 1]'(by wr_omega) = start G u + (G u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD G (by wr_omega), start_succ]
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : offScan n M c st ((G u).take (start G u - start G u)) = st := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list h S.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list q (qcells n S.2.1)) hS0).symm
  sep_apply (congrArg (fun S => Assn.list seen S.2.2.1) hS0).symm
  sep_apply (congrArg (fun S => Assn.list nlist (padList cap (prevN ++ S.2.2.2))) hS0).symm
  sep_apply (congrArg (fun S => np ↦ (prevN.length + S.2.2.2.length)) hS0).symm
  have hS0' : st.2.1.length = (offScan n M c st ((G u).take (start G u - start G u))).2.1.length := by
    rw [hS0]
  rw [hS0']
  sep_for (fun j (t : ℕ × ℕ) =>
    ⟨[o, nb, n, mx, h, q, seen, nlist, np, u, c,
      (offScan n M c st ((G u).take (j - start G u))).2.1.length,
      start G u, start G u + (G u).length, j, t.1, t.2],
      start G u ≤ j,
      65 * (start G u + (G u).length - j) + 5,
      [Assn.list o (offsets n G), Assn.list nb (targets n G), Assn.list mx M,
       Assn.list h (offScan n M c st ((G u).take (j - start G u))).1,
       Assn.list q (qcells n (offScan n M c st ((G u).take (j - start G u))).2.1),
       Assn.list seen (offScan n M c st ((G u).take (j - start G u))).2.2.1,
       Assn.list nlist (padList cap (prevN ++ (offScan n M c st ((G u).take (j - start G u))).2.2.2)),
       np ↦ (prevN.length + (offScan n M c st ((G u).take (j - start G u))).2.2.2.length)]⟩)
    with ⟨v_t, nt_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start G u + r := ⟨j - start G u, by wr_omega⟩
    have hr : r < (G u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start G u + r + 1 - start G u = r + 1 by wr_omega, offScan_take_succ n M c st hr]
    have hsub : ∀ v ∈ (G u).take r, v < n := fun v hv => hG u hu v (List.mem_of_mem_take hv)
    obtain ⟨hgS, hlenS, -⟩ := offScan_spec hsub hgood hc
    have htake_len : ((G u).take r).length = r := by simp; wr_omega
    rw [htake_len] at hlenS
    generalize offScan n M c st ((G u).take r) = S at hgS hlenS ⊢
    obtain ⟨L', Q', seen', curN'⟩ := S
    simp only at hgS hlenS ⊢
    have hlt := length_targets n G
    have hsu := start_succ G u
    have hsn := start_mono G (show u + 1 ≤ n by wr_omega)
    have hT : (targets n G)[start G u + r]'(by wr_omega) = (G u).getD r 0 := by
      rw [← List.getD_eq_getElem _ 0, targets_getD hu hr]
    have hv : (G u).getD r 0 < n := by
      rw [List.getD_eq_getElem _ _ hr]; exact hG u hu _ (List.getElem_mem hr)
    have hL' : L'.length = n := hgS.good.length
    have hql := length_qcells n Q'
    have hseen' : seen'.length = n := hgS.seen_len
    have hpadN : (padList cap (prevN ++ curN')).length = cap :=
      length_padList (by simp; wr_omega)
    sep_step -- v := mem[nb + j]
    rw [hT] at hv_1; subst hv_1
    have hgetM : M[(G u).getD r 0]'(by wr_omega) = M.getD ((G u).getD r 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hgetS : seen'[(G u).getD r 0]'(by wr_omega) = seen'.getD ((G u).getD r 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hgetL : L'[(G u).getD r 0]'(by wr_omega) = L'.getD ((G u).getD r 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mx + v]
    · have hMv : M.getD ((G u).getD r 0) 0 ≠ 0 := hgetM ▸ hcond
      sep_step -- if mem[seen + v] == c
      · have hsEq : seen'.getD ((G u).getD r 0) 0 = c := hgetS ▸ hcond_1
        dsimp only [offRelax]; rw [ite_pos' hMv, ite_pos' hsEq]
        sep_run
      · have hsNe : seen'.getD ((G u).getD r 0) 0 ≠ c := hgetS ▸ hcond_1
        dsimp only [offRelax]; rw [ite_pos' hMv, ite_neg' hsNe]
        sep_step -- mem[seen + v] := c
        sep_step -- nt := mem[np]
        subst hnt
        have hlen_app : (prevN ++ curN').length = prevN.length + curN'.length :=
          List.length_append
        have hsetN : (padList cap (prevN ++ curN')).set (prevN.length + curN'.length)
            ((G u).getD r 0) = padList cap (prevN ++ (curN' ++ [(G u).getD r 0])) := by
          rw [← hlen_app, padList_set_append (by wr_omega), List.append_assoc]
        sep_step -- mem[nlist + nt] := v
        rw [hsetN]
        sep_run
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
        sep_entail
    · have hMv : ¬ (M.getD ((G u).getD r 0) 0 ≠ 0) := by
        rw [← hgetM]; exact not_not.2 hcond
      sep_step -- if mem[h + v] == n
      · have hLn : L'.getD ((G u).getD r 0) 0 = n := hgetL ▸ hcond_1
        have hQlt := hgS.good.length_lt hv hLn
        dsimp only [offRelax]; rw [ite_neg' hMv, ite_pos' hLn]
        sep_run
        exact qcells_append n Q' _
      · have hLne : L'.getD ((G u).getD r 0) 0 ≠ n := hgetL ▸ hcond_1
        dsimp only [offRelax]; rw [ite_neg' hMv, ite_neg' hLne]
        sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← adj_eq]
    sep_entail

/-! ### Outer and inner invariants for `compOff` -/

/-- Outer loop invariant of `compOff` at vertex `s`. -/
structure CompOffOuterInv (G : Graph) (M : List ℕ) (s c : ℕ) (Qs L seen : List ℕ)
    (N : ℕ → List ℕ) : Prop where
  s_le : s ≤ G.n
  good : Good G.n L Qs
  no_mark : ∀ x ∈ Qs, M.getD x 0 = 0
  c_le : c ≤ Qs.length
  seen_len : seen.length = G.n
  seen_bound : ∀ v < G.n, seen.getD v 0 = G.n ∨ seen.getD v 0 < c
  covered : ∀ v < s, M.getD v 0 = 0 → v ∈ Qs
  label_lt : ∀ v ∈ Qs, L.getD v 0 < c
  closed : ∀ u ∈ Qs, ∀ v ∈ incNbrList G u, M.getD v 0 = 0 → v ∈ Qs ∧ L.getD v 0 = L.getD u 0
  same_reach : ∀ u (hu : u ∈ Qs) v (hv : v ∈ Qs), L.getD u 0 = L.getD v 0 →
    (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ markSet M}).Reachable
      ⟨u, good.lt u hu, fun h => h.2 (no_mark u hu)⟩
      ⟨v, good.lt v hv, fun h => h.2 (no_mark v hv)⟩
  attained : ∀ k < c, ∃ u < s, u ∈ Qs ∧ L.getD u 0 = k
  first_ord : ∀ u ∈ Qs, ∀ k < L.getD u 0, ∃ v < u, v ∈ Qs ∧ L.getD v 0 = k
  nbrs_ok : ∀ k < c, (N k).Nodup ∧
    ∀ x, x ∈ N k ↔ x < G.n ∧ M.getD x 0 ≠ 0 ∧ ∃ u ∈ Qs, L.getD u 0 = k ∧ G.adj.Adj u x
  start_le : start N c ≤ degsum (incNbrList G) Qs

/-- Inner BFS loop invariant of `compOff` while exploring component `c` from `s`. -/
structure CompOffInnerInv (G : Graph) (M : List ℕ) (s c hd : ℕ) (st : OffState)
    (N : ℕ → List ℕ) : Prop where
  s_lt : s < G.n
  s_unmarked : M.getD s 0 = 0
  off_good : OffGood G.n M c st
  hd_le : hd ≤ st.2.1.length
  c_lt : c < st.2.1.length
  src : s ∈ st.2.1
  src_val : st.1.getD s 0 = c
  covered : ∀ v < s, M.getD v 0 = 0 → v ∈ st.2.1 ∧ st.1.getD v 0 < c
  label_le : ∀ v ∈ st.2.1, st.1.getD v 0 ≤ c
  prev_closed : ∀ u ∈ st.2.1, st.1.getD u 0 < c →
    ∀ v ∈ incNbrList G u, M.getD v 0 = 0 → v ∈ st.2.1 ∧ st.1.getD v 0 = st.1.getD u 0
  done_closed : ∀ u ∈ st.2.1.take hd,
    ∀ v ∈ incNbrList G u, M.getD v 0 = 0 → v ∈ st.2.1 ∧ st.1.getD v 0 = st.1.getD u 0
  cur_reach : ∀ v (hv : v ∈ st.2.1), st.1.getD v 0 = c →
    (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ markSet M}).Reachable
      ⟨s, s_lt, fun h => h.2 s_unmarked⟩
      ⟨v, off_good.good.lt v hv, fun h => h.2 (off_good.no_mark v hv)⟩
  prev_reach : ∀ u (hu : u ∈ st.2.1) v (hv : v ∈ st.2.1), st.1.getD u 0 < c →
    st.1.getD u 0 = st.1.getD v 0 →
    (G.adj.induce {w : ℕ | w < G.n ∧ w ∉ markSet M}).Reachable
      ⟨u, off_good.good.lt u hu, fun h => h.2 (off_good.no_mark u hu)⟩
      ⟨v, off_good.good.lt v hv, fun h => h.2 (off_good.no_mark v hv)⟩
  attained : ∀ k < c, ∃ u < s, u ∈ st.2.1 ∧ st.1.getD u 0 = k
  prev_ord : ∀ u ∈ st.2.1, st.1.getD u 0 < c →
    ∀ k < st.1.getD u 0, ∃ v < u, v ∈ st.2.1 ∧ st.1.getD v 0 = k
  prev_nbrs : ∀ k < c, (N k).Nodup ∧
    ∀ x, x ∈ N k ↔ x < G.n ∧ M.getD x 0 ≠ 0 ∧ ∃ u ∈ st.2.1, st.1.getD u 0 = k ∧ G.adj.Adj u x
  curN_sub : ∀ x ∈ st.2.2.2, ∃ u ∈ st.2.1, st.1.getD u 0 = c ∧ G.adj.Adj u x
  done_nbrs : ∀ u ∈ st.2.1.take hd, st.1.getD u 0 = c →
    ∀ x ∈ incNbrList G u, M.getD x 0 ≠ 0 → x ∈ st.2.2.2
  todo_cur : ∀ v ∈ st.2.1.drop hd, st.1.getD v 0 = c
  nt_le : start N c + st.2.2.2.length ≤ degsum (incNbrList G) (st.2.1.take hd)

theorem compOffOuterInv_init (G : Graph) (M : List ℕ) :
    CompOffOuterInv G M 0 0 [] (List.replicate G.n G.n) (List.replicate G.n G.n) (fun _ => []) := by
  refine ⟨Nat.zero_le _, ⟨by simp, List.nodup_nil, by simp, ?_, by simp⟩, by simp, le_rfl,
    by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp [start, degsum]⟩
  · intro v hv; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; simp
  · intro v hv; left; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]

theorem CompOffOuterInv.step_skip {G : Graph} {M : List ℕ} {s c : ℕ} {Qs L seen : List ℕ}
    {N : ℕ → List ℕ} (ho : CompOffOuterInv G M s c Qs L seen N) (hs : s < G.n)
    (hskip : M.getD s 0 ≠ 0 ∨ L.getD s 0 ≠ G.n) :
    CompOffOuterInv G M (s + 1) c Qs L seen N := by
  refine ⟨by wr_omega, ho.good, ho.no_mark, ho.c_le, ho.seen_len, ho.seen_bound, ?_,
    ho.label_lt, ho.closed, ho.same_reach, ?_, ho.first_ord, ho.nbrs_ok, ho.start_le⟩
  · intro v hv hvM
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact ho.covered v hv hvM
    · rcases hskip with hM | hL
      · exact absurd hvM hM
      · exact (ho.good.mem_iff v hs).2 hL
  · intro k hk
    obtain ⟨u, hus, huQ, huL⟩ := ho.attained k hk
    exact ⟨u, by wr_omega, huQ, huL⟩

theorem CompOffOuterInv.start_inner {G : Graph} {M : List ℕ} {s c : ℕ} {Qs L seen : List ℕ}
    {N : ℕ → List ℕ} (ho : CompOffOuterInv G M s c Qs L seen N) (hs : s < G.n)
    (hsM : M.getD s 0 = 0) (hunvis : L.getD s 0 = G.n) :
    CompOffInnerInv G M s c Qs.length (L.set s c, Qs ++ [s], seen, []) N := by
  have hnot : s ∉ Qs := fun h => (ho.good.mem_iff s hs).1 h hunvis
  have hg' : Good G.n (L.set s c) (Qs ++ [s]) := by
    have := ho.good.relax ho.c_le hs
    rwa [relax_pos hunvis] at this
  have hsL : s < L.length := ho.good.length ▸ hs
  have hkeep : ∀ v ∈ Qs, (L.set s c).getD v 0 = L.getD v 0 := fun v hv =>
    getD_set_ne fun h => hnot (h ▸ hv)
  have hoff : OffGood G.n M c (L.set s c, Qs ++ [s], seen, []) := by
    refine ⟨hg', ?_, ho.seen_len, fun v hv => (ho.seen_bound v hv).imp id Nat.le_of_lt,
      List.nodup_nil, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ho.no_mark x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact hsM
    · intro v hv _
      simp only [List.not_mem_nil, iff_false]
      rcases ho.seen_bound v hv with h1 | h2
      · have := ho.good.length_lt hs hunvis; have := ho.c_le; wr_omega
      · wr_omega
  have hcle := ho.c_le
  refine ⟨hs, hsM, hoff, by simp, by simp; wr_omega, by simp, getD_set_self hsL, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · intro v hv hvM
    have hvQ := ho.covered v hv hvM
    exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ]; exact ho.label_lt v hvQ⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact Nat.le_of_lt (ho.label_lt v hv)
    · simp only [List.mem_singleton] at hv; subst hv; rw [getD_set_self hsL]
  · intro u hu huL v hv hvM
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨hvQ, hvL⟩ := ho.closed u hu v hv hvM
      exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hkeep u hu, hvL]⟩
    · simp only [List.mem_singleton] at hu; subst hu; rw [getD_set_self hsL] at huL; wr_omega
  · intro u hu v hv hvM
    rw [List.take_append_of_le_length le_rfl, List.take_length] at hu
    obtain ⟨hvQ, hvL⟩ := ho.closed u hu v hv hvM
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
      · simp only [List.mem_singleton] at hv; subst hv; rw [getD_set_self hsL] at huv; wr_omega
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
  · intro k hk
    obtain ⟨hnd, hiff⟩ := ho.nbrs_ok k hk
    refine ⟨hnd, fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨hx, hxM, u, huQ, huL, hadj⟩
      exact ⟨hx, hxM, u, List.mem_append_left _ huQ, by rw [hkeep u huQ, huL], hadj⟩
    · rintro ⟨hx, hxM, u, huQ, huL, hadj⟩
      rcases List.mem_append.1 huQ with huQ | huQ
      · exact ⟨hx, hxM, u, huQ, by rw [hkeep u huQ] at huL; exact huL, hadj⟩
      · simp only [List.mem_singleton] at huQ; subst huQ; rw [getD_set_self hsL] at huL; wr_omega
  · intro u hu huL
    rw [List.take_append_of_le_length le_rfl, List.take_length] at hu
    rw [hkeep u hu] at huL
    have := ho.label_lt u hu; wr_omega
  · intro v hv
    rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at hv
    simp only [List.mem_singleton] at hv; subst hv
    exact getD_set_self hsL
  · rw [List.take_append_of_le_length le_rfl, List.take_length]
    simpa using ho.start_le

theorem CompOffInnerInv.step {G : Graph} (hG : G.IsValid) {M : List ℕ} {s c hd : ℕ}
    {st : OffState} {N : ℕ → List ℕ} (hi : CompOffInnerInv G M s c hd st N)
    (hhd : hd < st.2.1.length) :
    CompOffInnerInv G M s c (hd + 1)
      (offScan G.n M c st (incNbrList G (st.2.1.getD hd 0))) N := by
  rcases st with ⟨L, Qs, seen, curN⟩
  dsimp only at hi hhd ⊢
  generalize hu : Qs.getD hd 0 = u
  have huQ : u ∈ Qs := by rw [← hu, List.getD_eq_getElem _ _ hhd]; exact List.getElem_mem hhd
  have huDrop : u ∈ Qs.drop hd := by
    rw [← hu, List.getD_eq_getElem _ _ hhd, List.drop_eq_getElem_cons hhd]
    exact List.mem_cons_self ..
  have huC : L.getD u 0 = c := hi.todo_cur u huDrop
  have htake : Qs.take (hd + 1) = Qs.take hd ++ [u] := by
    rw [← hu, List.getD_eq_getElem _ _ hhd, List.take_add_one, List.getElem?_eq_getElem hhd]; rfl
  obtain ⟨hg', hlenN, ⟨newQ, hnewQ, hnewQG, hnewQL, holdL⟩,
    ⟨newN, hnewN, hnewNG⟩, hallQ, hallN⟩ :=
    offScan_spec (fun v hv => incNbrList_lt hG hv) hi.off_good (Nat.le_of_lt hi.c_lt)
  generalize hS : offScan G.n M c (L, Qs, seen, curN) (incNbrList G u) = S
    at hg' hlenN hnewQ hnewQL holdL hnewN hallQ hallN
  obtain ⟨L', Q', seen', curN'⟩ := S
  simp only at hg' hlenN hnewQ hnewQL holdL hnewN hallQ hallN ⊢
  subst hnewQ; subst hnewN
  have hkeep : ∀ v ∈ Qs, L'.getD v 0 = L.getD v 0 := fun v hv =>
    holdL v fun h => (hnewQG v h).2.1 hv
  have hdeg_step : degsum (incNbrList G) ((Qs ++ newQ).take (hd + 1)) =
      degsum (incNbrList G) (Qs.take hd) + (incNbrList G u).length := by
    rw [List.take_append_of_le_length (by wr_omega), ← hu]
    exact degsum_take_succ (incNbrList G) hhd
  have hclt : c < Qs.length := hi.c_lt
  have hll : ∀ v ∈ Qs, L.getD v 0 ≤ c := hi.label_le
  refine ⟨hi.s_lt, hi.s_unmarked, hg', by simp; wr_omega, by simp; wr_omega,
    List.mem_append_left _ hi.src, by rw [hkeep s hi.src, hi.src_val], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hvM
    obtain ⟨hvQ, hvL⟩ := hi.covered v hv hvM
    exact ⟨List.mem_append_left _ hvQ, by rw [hkeep v hvQ]; exact hvL⟩
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv]; exact hi.label_le v hv
    · rw [hnewQL v hv]
  · intro x hx hxL y hy hyM
    rcases List.mem_append.1 hx with hx | hx
    · rw [hkeep x hx] at hxL
      obtain ⟨hyQ, hyL⟩ := hi.prev_closed x hx hxL y hy hyM
      exact ⟨List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hkeep x hx, hyL]⟩
    · rw [hnewQL x hx] at hxL; wr_omega
  · intro x hx y hy hyM
    rw [List.take_append_of_le_length (by wr_omega), htake] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxQ : x ∈ Qs := List.mem_of_mem_take hx
      obtain ⟨hyQ, hyL⟩ := hi.done_closed x hx y hy hyM
      exact ⟨List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hkeep x hxQ, hyL]⟩
    · simp only [List.mem_singleton] at hx; subst hx
      have hyQ' : y ∈ Qs ++ newQ := hallQ y hy hyM
      refine ⟨hyQ', ?_⟩
      rw [hkeep x huQ, huC]
      rcases List.mem_append.1 hyQ' with hyQ | hyN
      · rw [hkeep y hyQ]
        by_contra hne
        have hyLt : L.getD y 0 < c := by have := hll y hyQ; wr_omega
        have hxEq : L.getD x 0 = L.getD y 0 :=
          (hi.prev_closed y hyQ hyLt x (incNbrList_symm hy) (hi.off_good.no_mark x huQ)).2
        wr_omega
      · exact hnewQL y hyN
  · intro v hv hvL
    rcases List.mem_append.1 hv with hv | hv
    · rw [hkeep v hv] at hvL
      exact hi.cur_reach v hv hvL
    · have hvu := (hnewQG v hv).1
      have hru := hi.cur_reach u huQ huC
      exact hru.trans (induce_reachable_of_mem_incNbrList (X := markSet M) (hi.off_good.good.lt u huQ)
        (fun h => h.2 (hi.off_good.no_mark u huQ))
        (hg'.good.lt v (List.mem_append_right _ hv))
        (fun h => h.2 (hg'.no_mark v (List.mem_append_right _ hv))) hvu)
  · intro x hx y hy hxL hxy
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hy with hy | hy
      · rw [hkeep x hx] at hxL hxy; rw [hkeep y hy] at hxy
        exact hi.prev_reach x hx y hy hxL hxy
      · rw [hnewQL y hy] at hxy; wr_omega
    · rw [hnewQL x hx] at hxL; wr_omega
  · intro k hk
    obtain ⟨x, hxs, hxQ, hxL⟩ := hi.attained k hk
    exact ⟨x, hxs, List.mem_append_left _ hxQ, by rw [hkeep x hxQ, hxL]⟩
  · intro x hx hxL k hk
    rcases List.mem_append.1 hx with hx | hx
    · rw [hkeep x hx] at hxL hk
      obtain ⟨y, hyx, hyQ, hyL⟩ := hi.prev_ord x hx hxL k hk
      exact ⟨y, hyx, List.mem_append_left _ hyQ, by rw [hkeep y hyQ, hyL]⟩
    · rw [hnewQL x hx] at hxL; wr_omega
  · intro k hk
    obtain ⟨hnd, hiff⟩ := hi.prev_nbrs k hk
    refine ⟨hnd, fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨hx, hxM, v, hvQ, hvL, hadj⟩
      exact ⟨hx, hxM, v, List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hvL], hadj⟩
    · rintro ⟨hx, hxM, v, hvQ, hvL, hadj⟩
      rcases List.mem_append.1 hvQ with hvQ | hvQ
      · exact ⟨hx, hxM, v, hvQ, by rw [hkeep v hvQ] at hvL; exact hvL, hadj⟩
      · rw [hnewQL v hvQ] at hvL; wr_omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨v, hvQ, hvL, hadj⟩ := hi.curN_sub x hx
      exact ⟨v, List.mem_append_left _ hvQ, by rw [hkeep v hvQ, hvL], hadj⟩
    · obtain ⟨hxG, hxM⟩ := hnewNG x hx
      have hne : u ≠ x := fun h => hxM (h ▸ hi.off_good.no_mark u huQ)
      exact ⟨u, List.mem_append_left _ huQ, by rw [hkeep u huQ, huC],
        adj_iff_mem_incNbrList.2 ⟨hne, hxG⟩⟩
  · intro x hx hxL y hy hyM
    rw [List.take_append_of_le_length (by wr_omega), htake] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxQ : x ∈ Qs := List.mem_of_mem_take hx
      rw [hkeep x hxQ] at hxL
      exact List.mem_append_left _ (hi.done_nbrs x hx hxL y hy hyM)
    · simp only [List.mem_singleton] at hx; subst hx
      exact hallN y hy hyM
  · intro v hv
    rw [List.drop_append_of_le_length (by wr_omega)] at hv
    rcases List.mem_append.1 hv with hv | hv
    · have hvQ : v ∈ Qs := List.mem_of_mem_drop hv
      have hvD : v ∈ Qs.drop hd := by
        rw [List.drop_eq_getElem_cons hhd]
        exact List.mem_cons_of_mem _ hv
      rw [hkeep v hvQ]; exact hi.todo_cur v hvD
    · exact hnewQL v hv
  · dsimp only
    rw [hdeg_step]
    have hnt : start N c + curN.length ≤ degsum (incNbrList G) (Qs.take hd) := hi.nt_le
    wr_omega

theorem start_update_lt (N : ℕ → List ℕ) (c : ℕ) (l : List ℕ) :
    ∀ k ≤ c, start (Function.update N c l) k = start N k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [start_succ, start_succ, ih (by wr_omega), Function.update_of_ne (by wr_omega)]

theorem offsets_update_succ (N : ℕ → List ℕ) (c : ℕ) (l : List ℕ) :
    offsets (c + 1) (Function.update N c l) = offsets c N ++ [start N c + l.length] := by
  rw [offsets, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.ext_getElem (by simp [offsets]) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [offsets, List.getElem_map, List.getElem_range]
    exact start_update_lt N c l i (by wr_omega)
  · rw [start_succ, start_update_lt N c l c le_rfl, Function.update_self]

theorem targets_update_succ (N : ℕ → List ℕ) (c : ℕ) (l : List ℕ) :
    targets (c + 1) (Function.update N c l) = targets c N ++ l := by
  rw [targets_succ, Function.update_self]
  congr 1
  simp only [targets]
  refine List.flatMap_congr fun i hi => ?_
  simp only [List.mem_range] at hi
  exact Function.update_of_ne (by wr_omega) _ _

theorem CompOffInnerInv.finish {G : Graph} (_hG : G.IsValid) {M : List ℕ} {s c : ℕ}
    {st : OffState} {N : ℕ → List ℕ}
    (hi : CompOffInnerInv G M s c st.2.1.length st N) :
    CompOffOuterInv G M (s + 1) (c + 1) st.2.1 st.1 st.2.2.1 (Function.update N c st.2.2.2) := by
  rcases st with ⟨L, Qs, seen, curN⟩
  dsimp only at hi ⊢
  have hslt := hi.s_lt
  have hclt := hi.c_lt
  have hll : ∀ v ∈ Qs, L.getD v 0 ≤ c := hi.label_le
  have hsb : ∀ v < G.n, seen.getD v 0 = G.n ∨ seen.getD v 0 ≤ c := hi.off_good.seen_bound
  refine ⟨by wr_omega, hi.off_good.good, hi.off_good.no_mark, hclt, hi.off_good.seen_len,
    fun v hv => (hsb v hv).imp id (by wr_omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hvM
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · exact (hi.covered v hv hvM).1
    · exact hi.src
  · intro v hv; have := hll v hv; wr_omega
  · intro u hu v hv hvM
    exact hi.done_closed u (by rw [List.take_length]; exact hu) v hv hvM
  · intro u hu v hv huv
    by_cases hlt : L.getD u 0 < c
    · exact hi.prev_reach u hu v hv hlt huv
    · have huC : L.getD u 0 = c := by have := hll u hu; wr_omega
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
    · have huC : L.getD u 0 = c := by have := hll u hu; wr_omega
      have hkc : k < c := by wr_omega
      have hsu : s ≤ u := by
        by_contra hlt'
        have hcov : L.getD u 0 < c := (hi.covered u (by wr_omega) (hi.off_good.no_mark u hu)).2
        wr_omega
      obtain ⟨v, hvs, hvQ, hvL⟩ := hi.attained k hkc
      exact ⟨v, by wr_omega, hvQ, hvL⟩
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [Function.update_of_ne (by wr_omega)]
      exact hi.prev_nbrs k hk
    · rw [Function.update_self]
      refine ⟨hi.off_good.curN_nodup, fun x => ?_⟩
      constructor
      · intro hx
        obtain ⟨hx_lt, hxM⟩ := hi.off_good.curN_ok x hx
        obtain ⟨u, huQ, huL, hadj⟩ := hi.curN_sub x hx
        exact ⟨hx_lt, hxM, u, huQ, huL, hadj⟩
      · rintro ⟨_, hxM, u, huQ, huL, hadj⟩
        exact hi.done_nbrs u (by rw [List.take_length]; exact huQ) huL x
          (adj_iff_mem_incNbrList.1 hadj).2 hxM
  · rw [start_succ, start_update_lt N c curN c le_rfl, Function.update_self]
    have hnt := hi.nt_le
    rw [List.take_length] at hnt
    exact hnt

theorem CompOffOuterInv.isCompOff {G : Graph} (hG : G.IsValid) {M : List ℕ} (hMlen : M.length = G.n)
    {c : ℕ} {Qs L seen : List ℕ} {N : ℕ → List ℕ}
    (ho : CompOffOuterInv G M G.n c Qs L seen N) :
    IsCompOff G (markSet M) c L N ∧ start N c ≤ G.m + G.m := by
  have hmem_iff : ∀ u < G.n, u ∈ markSet M ↔ M.getD u 0 ≠ 0 := fun u hu => by
    simp [markSet, hMlen, hu]
  have hcov : ∀ u < G.n, u ∉ markSet M → u ∈ Qs := fun u hu huX =>
    ho.covered u hu (by rw [hmem_iff u hu] at huX; exact not_not.1 huX)
  have hstart : start N c ≤ G.m + G.m := by
    calc start N c ≤ degsum (incNbrList G) Qs := ho.start_le
      _ ≤ start (incNbrList G) G.n := degsum_le ho.good.nodup ho.good.lt
      _ = G.m + G.m := start_incNbrList_eq hG
  refine ⟨⟨ho.good.length, le_trans ho.c_le ho.good.length_le, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstart⟩
  · intro u hu huX
    have huM : M.getD u 0 ≠ 0 := (hmem_iff u hu).1 huX
    by_contra hne
    exact huM (ho.no_mark u ((ho.good.mem_iff u hu).2 hne))
  · intro u hu huX
    exact ho.label_lt u (hcov u hu huX)
  · intro u hu huX v hv hvX
    constructor
    · intro heq
      exact ho.same_reach u (hcov u hu huX) v (hcov v hv hvX) heq
    · intro hr
      refine eq_of_closed_of_induce_reachable ?_ hu huX hv hvX hr
      intro x hx hxX y hy hyX
      have hyM : M.getD y 0 = 0 := by
        have hylt := incNbrList_lt hG hy
        rw [hmem_iff y hylt] at hyX; exact not_not.1 hyX
      exact (ho.closed x (hcov x hx hxX) y hy hyM).2
  · intro k hk
    obtain ⟨u, hun, huQ, huL⟩ := ho.attained k hk
    exact ⟨u, hun, fun h => h.2 (ho.no_mark u huQ), huL⟩
  · intro u hu huX k hk
    obtain ⟨v, hvu, hvQ, hvL⟩ := ho.first_ord u (hcov u hu huX) k hk
    exact ⟨v, hvu, fun h => h.2 (ho.no_mark v hvQ), hvL⟩
  · intro k hk
    obtain ⟨hnd, hiff⟩ := ho.nbrs_ok k hk
    refine ⟨hnd, fun x => ?_⟩
    rw [hiff x]
    constructor
    · rintro ⟨hx, hxM, u, huQ, huL, hadj⟩
      exact ⟨hx, (hmem_iff x hx).2 hxM, u, ho.good.lt u huQ,
        fun h => h.2 (ho.no_mark u huQ), huL, hadj⟩
    · rintro ⟨hx, hxX, u, hu, huX, huL, hadj⟩
      exact ⟨hx, (hmem_iff x hx).1 hxX, u, hcov u hu huX, huL, hadj⟩

/-! ### Inner BFS loop for one component off `X` -/

/-- Run BFS from the queued frontier `[hd, tl)` in `G - X`, labeling reached vertices with `c` and
appending deduplicated neighbours in `X` to `nlist`. Returns the final queue length `tl`. -/
wram_def compOffBfs (scanP : ℕ) (o, nb, n, mx, h, q, seen, nlist, np, c, hd, tl) {
  while hd < tl {
    u := mem[q + hd]
    hd := hd + 1
    tl := scanP(o, nb, n, mx, h, q, seen, nlist, np, u, c, tl)
  }
  return tl
}

/-- Amortized credit potential for `compOffBfs`: pays for the remaining unscanned vertices and
incidences. -/
def offPot (G : Graph) (hd : ℕ) (Qs : List ℕ) : ℕ :=
  95 * (G.n - hd) + 75 * (start (incNbrList G) G.n - degsum (incNbrList G) (Qs.take hd))

/-- Specification of `compOffBfs`: takes the potential `offPot G hd st.2.1` and returns the
remaining potential `offPot G st'.2.1.length st'.2.1` after completing component `c`. -/
def compOffBfsSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × ℕ × ℕ × OffState × (ℕ → List ℕ)) where
  pre := fun (G, M, s, c, hd, st, N) args =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (q : ℕ) (seen : ℕ) (nlist : ℕ) (np : ℕ),
    ⌜args = [o, nb, G.n, mx, h, q, seen, nlist, np, c, hd, st.2.1.length] ∧
      G.IsValid ∧ M.length = G.n ∧ G.m + G.m < 2 ^ w ∧ CompOffInnerInv G M s c hd st N⌝ *
      Assn.adj o nb G.n (incNbrList G) *
      Assn.list mx M *
      Assn.list h st.1 *
      Assn.list q (qcells G.n st.2.1) *
      Assn.list seen st.2.2.1 *
      Assn.list nlist (padList (G.m + G.m) (targets c N ++ st.2.2.2)) *
      (np ↦ (start N c + st.2.2.2.length)) *
      $ (offPot G hd st.2.1 : ℤ)
  post := fun (G, M, s, c, hd, st, N) args ret =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (q : ℕ) (seen : ℕ) (nlist : ℕ) (np : ℕ) (st' : OffState),
    ⌜args = [o, nb, G.n, mx, h, q, seen, nlist, np, c, hd, st.2.1.length] ∧
      ret = st'.2.1.length ∧ CompOffInnerInv G M s c st'.2.1.length st' N⌝ *
      Assn.adj o nb G.n (incNbrList G) *
      Assn.list mx M *
      Assn.list h st'.1 *
      Assn.list q (qcells G.n st'.2.1) *
      Assn.list seen st'.2.2.1 *
      Assn.list nlist (padList (G.m + G.m) (targets c N ++ st'.2.2.2)) *
      (np ↦ (start N c + st'.2.2.2.length)) *
      $ (offPot G st'.2.1.length st'.2.1 : ℤ)

theorem compOffBfs_meets {w : ℕ} {p : Program} {f scanP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (compOffBfs scanP))
    (hscan : Meets w p scanP ((compOffScanSpec w).withCost fun x _ =>
      75 * (x.2.2.1 x.2.2.2.2.2.2.1).length + 35)) :
    Meets w p f ((compOffBfsSpec w).withCost fun _ _ => 25) := by
  sep_enter ⟨G, M, s, c, hd0, st0, N⟩ with hvalid hMlen hm2_fit hinv0
  have hstart : start (incNbrList G) G.n = G.m + G.m := start_incNbrList_eq hvalid
  sep_while (fun (x : ℕ × OffState × ℕ) =>
    (⟨[o, nb, G.n, mx, h, q, seen, nlist, np, c, x.1, x.2.1.2.1.length, x.2.2],
      CompOffInnerInv G M s c x.1 x.2.1 N,
      (offPot G x.1 x.2.1.2.1 : ℤ) + 15,
      [Assn.adj o nb G.n (incNbrList G), Assn.list mx M,
       Assn.list h x.2.1.1, Assn.list q (qcells G.n x.2.1.2.1),
       Assn.list seen x.2.1.2.2.1,
       Assn.list nlist (padList (G.m + G.m) (targets c N ++ x.2.1.2.2.2)),
       np ↦ (start N c + x.2.1.2.2.2.length)]⟩ : SInv))
    (fun x => G.n - x.1) from (hd0, st0, 0) with ⟨hd, st, u⟩
  · have hgood := hinv.off_good.good
    have hle := hgood.length_le
    have huQ : st.2.1.getD hd 0 ∈ st.2.1 := by
      rw [List.getD_eq_getElem _ _ hcond]; exact List.getElem_mem hcond
    have hun := hgood.lt _ huQ
    have hc_lt := hinv.c_lt
    have hql := length_qcells G.n st.2.1
    have hstep := hinv.step hvalid hcond
    have hdeg_s := degsum_take_succ (incNbrList G) hcond
    have hdeg' := degsum_le (G := incNbrList G)
      (hstep.off_good.good.nodup.sublist (List.take_sublist (hd + 1) _))
      (fun x hx => hstep.off_good.good.lt x (List.mem_of_mem_take hx))
    have hpre : (offScan G.n M c st (incNbrList G (st.2.1.getD hd 0))).2.1.take (hd + 1) =
        st.2.1.take (hd + 1) := by
      obtain ⟨-, -, ⟨newQ, hnewQ, -⟩, -⟩ :=
        offScan_spec (fun v hv => incNbrList_lt hvalid hv) hinv.off_good (Nat.le_of_lt hc_lt)
      rw [hnewQ, List.take_append_of_le_length (by wr_omega)]
    rw [hpre] at hdeg'
    have hnt_le := hinv.nt_le
    have hcap : (targets c N).length + st.2.2.2.length + (incNbrList G (st.2.1.getD hd 0)).length ≤
        G.m + G.m := by
      rw [length_targets]; wr_omega
    sep_step -- u := mem[q + hd]
    rw [qcells_getElem] at hu_1; subst hu_1
    sep_step -- hd := hd + 1
    rw [← length_targets c N]
    sep_step -- tl := scanP(...)
    · exact fun x _ v hv => incNbrList_lt hvalid hv
    · exact hinv.off_good
    · have hst_eta : (st.1, st.2.1, st.2.2.1, st.2.2.2) = st := rfl
      rw [hst_eta, offPot, offPot, hpre]
      push_cast; wr_omega
  · obtain rfl : hd = st.2.1.length := by have := hinv.hd_le; wr_omega
    sep_run

/-! ### The `compOffLoop` and `compOff` procedures -/

/-- Bundled CSR-buffer assertion for `noff`, `nlist`, and `np` in `compOffLoop`, exposing `c` and `N`
directly as arguments so the symbolic executor matches loop invariants without unfolding
`offsets` or `targets`. -/
private def offCSR (noff nlist np n m2 c : ℕ) (N : ℕ → List ℕ) : Assn :=
  Assn.list noff (padList (n + 1) (offsets c N)) *
  Assn.list nlist (padList m2 (targets c N)) *
  (np ↦ start N c)

private theorem offCSR_eq (noff nlist np n m2 c : ℕ) (N : ℕ → List ℕ) :
    offCSR noff nlist np n m2 c N =
      Assn.list noff (padList (n + 1) (offsets c N)) *
      Assn.list nlist (padList m2 (targets c N)) *
      (np ↦ start N c) := rfl

private theorem offCSR_fold {noff nlist np n m2 c : ℕ} {N : ℕ → List ℕ} {curN : List ℕ}
    (hc : c < n) :
    Assn.list noff ((padList (n + 1) (offsets c N)).set (c + 1) (start N c + curN.length)) *
    Assn.list nlist (padList m2 (targets c N ++ curN)) *
    (np ↦ start N c + curN.length) =
    offCSR noff nlist np n m2 (c + 1) (Function.update N c curN) := by
  have hset_off : (padList (n + 1) (offsets c N)).set (c + 1) (start N c + curN.length) =
      padList (n + 1) (offsets (c + 1) (Function.update N c curN)) := by
    have hlen_off : (offsets c N).length = c + 1 := length_offsets c N
    conv_lhs => rw [← hlen_off]
    rw [padList_set_append (by wr_omega), ← offsets_update_succ]
  have htar := targets_update_succ N c curN
  have hst_upd : start (Function.update N c curN) (c + 1) = start N c + curN.length := by
    rw [start_succ, start_update_lt N c curN c le_rfl, Function.update_self]
  rw [offCSR, hset_off, ← htar, ← hst_upd]

/-- Outer vertex-scan loop of `compOff`: given initialized label, timestamp, queue, and CSR
buffers, discovers every component of `G - X` in first-vertex order and records its deduplicated
neighbours in `X`. -/
wram_def compOffLoop (bfsP : ℕ) (o, nb, n, mx, h, noff, nlist, q, seen, np) {
  c := 0
  tl := 0
  s := 0
  while s < n {
    if mem[mx + s] {
      skip
    } else {
      if mem[h + s] == n {
        mem[h + s] := c
        mem[q + tl] := s
        tl := bfsP(o, nb, n, mx, h, q, seen, nlist, np, c, tl, tl + 1)
        nt := mem[np]
        mem[noff + c + 1] := nt
        c := c + 1
      }
    }
    s := s + 1
  }
  return c
}

/-- Specification of `compOffLoop`. -/
def compOffLoopSpec (w : ℕ) : Spec (Graph × List ℕ) where
  pre := fun (G, M) args =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (noff : ℕ) (nlist : ℕ) (q : ℕ) (seen : ℕ) (np : ℕ),
    ⌜args = [o, nb, G.n, mx, h, noff, nlist, q, seen, np] ∧
      G.IsValid ∧ M.length = G.n ∧ G.m + G.m < 2 ^ w⌝ *
      Assn.adj o nb G.n (incNbrList G) *
      Assn.list mx M *
      Assn.list h (List.replicate G.n G.n) *
      Assn.list noff (padList (G.n + 1) (offsets 0 (fun _ => []))) *
      Assn.list nlist (padList (G.m + G.m) []) *
      Assn.list q (qcells G.n []) *
      Assn.list seen (List.replicate G.n G.n) *
      (np ↦ 0)
  post := fun (G, M) args c =>
    ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ) (noff : ℕ) (nlist : ℕ) (q : ℕ) (seen : ℕ) (np : ℕ)
      (L : List ℕ) (Qs : List ℕ) (seen' : List ℕ) (N : ℕ → List ℕ),
    ⌜args = [o, nb, G.n, mx, h, noff, nlist, q, seen, np] ∧
      IsCompOff G (markSet M) c L N ∧ start N c ≤ G.m + G.m ∧ seen'.length = G.n⌝ *
      Assn.adj o nb G.n (incNbrList G) *
      Assn.list mx M *
      Assn.list h L *
      Assn.list noff (padList (G.n + 1) (offsets c N)) *
      Assn.list nlist (padList (G.m + G.m) (targets c N)) *
      Assn.list q (qcells G.n Qs) *
      Assn.list seen seen' *
      (np ↦ start N c)

theorem compOffLoop_meets {w : ℕ} {p : Program} {f bfsP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (compOffLoop bfsP))
    (hbfs : Meets w p bfsP ((compOffBfsSpec w).withCost fun _ _ => 25)) :
    Meets w p f ((compOffLoopSpec w).withCost fun x _ => 210 * x.1.n + 150 * x.1.m + 40) := by
  sep_enter ⟨G, M⟩ with hvalid hMlen hm2_fit
  have hstart : start (incNbrList G) G.n = G.m + G.m := start_incNbrList_eq hvalid
  have hcsr0 :
      Assn.list noff (padList (G.n + 1) (offsets 0 (fun _ => []))) *
      Assn.list nlist (padList (G.m + G.m) []) *
      (np ↦ 0) =
      offCSR noff nlist np G.n (G.m + G.m) 0 (fun _ => []) := by
    simp only [offCSR, targets, start_zero, List.flatMap_nil, List.range_zero]
  sep_apply hcsr0
  sep_step -- c := 0
  sep_step -- tl := 0
  sep_step -- s := 0
  have hinit := compOffOuterInv_init G M
  sep_while (fun (st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) × ℕ) =>
    (⟨[o, nb, G.n, mx, h, noff, nlist, q, seen, np,
      st.2.1, st.2.2.1.length, st.1, st.2.2.2.2.2.2],
      CompOffOuterInv G M st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      115 * (G.n - st.1) + (offPot G st.2.2.1.length st.2.2.1 : ℤ) + 20,
      [Assn.adj o nb G.n (incNbrList G), Assn.list mx M,
       Assn.list h st.2.2.2.1,
       offCSR noff nlist np G.n (G.m + G.m) st.2.1 st.2.2.2.2.2.1,
       Assn.list q (qcells G.n st.2.2.1),
       Assn.list seen st.2.2.2.2.1]⟩ : SInv))
    (fun st => G.n - st.1)
    from (0, 0, [], List.replicate G.n G.n, List.replicate G.n G.n, fun _ => [], 0)
    with ⟨s, c, Qs, L, seen_l, N, nt_t⟩
  · have hLlen := hinv.good.length
    have hqlen := length_qcells G.n Qs
    have hQle := hinv.good.length_le
    have hc_le := hinv.c_le
    have hdeg := degsum_le (G := incNbrList G) hinv.good.nodup hinv.good.lt
    have hgetM : M[s]'(by wr_omega) = M.getD s 0 := (List.getD_eq_getElem _ _ _).symm
    have hgetL : L[s]'(by wr_omega) = L.getD s 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[mx + s]
    · have hMs : M.getD s 0 ≠ 0 := hgetM ▸ hcond_1
      have hnext := hinv.step_skip hcond (Or.inl hMs)
      sep_run
    · have hMs : M.getD s 0 = 0 := hgetM ▸ hcond_1
      sep_step -- if mem[h + s] == n
      · have hunvis : L.getD s 0 = G.n := hgetL ▸ hcond_2
        have hQlt := hinv.good.length_lt hcond hunvis
        have hstart_in := hinv.start_inner hcond hMs hunvis
        have htake0 : (Qs ++ [s]).take Qs.length = Qs := by
          rw [List.take_append_of_le_length le_rfl, List.take_length]
        have hpot0 : offPot G Qs.length (Qs ++ [s]) = offPot G Qs.length Qs := by
          simp only [offPot, htake0, List.take_length]
        have hnil_app : targets c N = targets c N ++ [] := (List.append_nil _).symm
        have hnt0 : start N c = start N c + ([] : List ℕ).length := rfl
        sep_apply offCSR_eq noff nlist np G.n (G.m + G.m) c N
        sep_step -- assoc
        sep_step -- mem[h + s] := c
        sep_step -- assoc
        sep_step -- mem[q + tl] := s
        rw [qcells_append G.n Qs s]
        sep_apply (congrArg (fun l => Assn.list nlist (padList (G.m + G.m) l)) hnil_app)
        rw [hnt0]
        sep_step -- assoc
        sep_step from (G, M, s, c, Qs.length, (L.set s c, Qs ++ [s], seen_l, []), N)
        have hfin := CompOffInnerInv.finish hvalid h_2
        rcases st' with ⟨L', Qs', seen', curN'⟩
        dsimp only at h_2 hfin ⊢
        obtain ⟨N', hN'⟩ : ∃ N', N' = Function.update N c curN' := ⟨_, rfl⟩
        rw [← hN'] at hfin
        have hQle' := hfin.good.length_le
        have hc_lt' := h_2.c_lt
        have hnoff_len : (padList (G.n + 1) (offsets c N)).length = G.n + 1 :=
          length_padList (by rw [length_offsets]; wr_omega)
        sep_step -- assoc
        sep_step -- nt := mem[np]
        subst hnt
        sep_step -- assoc
        sep_step -- mem[noff + c + 1] := nt
        have hfold := (offCSR_fold (noff := noff) (nlist := nlist) (np := np)
          (n := G.n) (m2 := G.m + G.m) (N := N) (curN := curN') (by wr_omega)).trans
          (congrArg (offCSR noff nlist np G.n (G.m + G.m) (c + 1)) hN'.symm)
        sep_apply hfold
        clear hfold hN'
        sep_run
      · have hvis : L.getD s 0 ≠ G.n := hgetL ▸ hcond_2
        have hnext := hinv.step_skip hcond (Or.inr hvis)
        sep_run
  · obtain rfl : s = G.n := by have := hinv.s_le; wr_omega
    obtain ⟨hcompOff, hstart_le⟩ := hinv.isCompOff hvalid hMlen
    have hseen_len := hinv.seen_len
    sep_apply offCSR_eq noff nlist np G.n (G.m + G.m) c N
    sep_run
  · simp only [offPot, degsum, List.take_nil, List.map_nil, List.sum_nil, List.length_nil]
    rw [hstart]; push_cast; wr_omega

/-- Label components of `G - X` (where `X` is marked in `mx`) and build deduplicated neighbour
lists `N_G(C) ⊆ X` in CSR arrays, allocating `4 * n + 2 * m + 2` cells from `h`, and return the
number of components `c`. -/
wram_def compOff (loopP : ℕ) (o, nb, n, mx, h) {
  m2 := mem[o + n]
  noff := h + n
  nlist := noff + n + 1
  q := nlist + m2
  seen := q + n
  np := seen + n
  for i in 0 .. n {
    mem[h + i] := n
    mem[seen + i] := n
  }
  c := loopP(o, nb, n, mx, h, noff, nlist, q, seen, np)
  return c
}

/-- Specification of `compOff`: from `Assn.adj o nb G.n (incNbrList G)`, mark array `M` at `mx`,
and `4 * G.n + 2 * G.m + 2 + r` tank cells at `h`, produces `compOffAssn h G (markSet M) c` and
returns the number of components `c` of `G - markSet M`. -/
def compOffSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ) where
  pre := fun (G, M, r) args => ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ),
    ⌜args = [o, nb, G.n, mx, h] ∧ G.IsValid ∧ M.length = G.n ∧
      h + G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 < 2 ^ w⌝ *
      Assn.adj o nb G.n (incNbrList G) * Assn.list mx M *
      Assn.tank h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1 + r)
  post := fun (G, M, r) args c => ⨆ (o : ℕ) (nb : ℕ) (mx : ℕ) (h : ℕ),
    ⌜args = [o, nb, G.n, mx, h]⌝ *
      Assn.adj o nb G.n (incNbrList G) * Assn.list mx M *
      compOffAssn h G (markSet M) c *
      Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) *
      Assn.tank (h + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)) r

/-- Explicit step bound of `compOff`. -/
def compOffCost (n m : ℕ) : ℕ := 260 * n + 150 * m + 130

theorem compOff_meets {w : ℕ} {p : Program} {f loopP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (compOff loopP))
    (hloop : Meets w p loopP ((compOffLoopSpec w).withCost fun x _ =>
      210 * x.1.n + 150 * x.1.m + 40)) :
    Meets w p f ((compOffSpec w).withCost fun x _ => compOffCost x.1.n x.1.m) := by
  sep_enter ⟨G, M, r⟩ with hvalid hMlen hfit
  have hstart : start (incNbrList G) G.n = G.m + G.m := start_incNbrList_eq hvalid
  sep_apply (adj_eq o nb G.n (incNbrList G)).symm
  have hlo := length_offsets G.n (incNbrList G)
  have hOn : (offsets G.n (incNbrList G))[G.n]'(by wr_omega) = G.m + G.m := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ le_rfl, hstart]
  sep_apply Assn.tank_take h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1) r
  sep_apply list_replicate_split h (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n) 1
  sep_apply list_replicate_split h (G.n + (G.n + 1) + (G.m + G.m) + G.n) G.n
  sep_apply list_replicate_split h (G.n + (G.n + 1) + (G.m + G.m)) G.n
  sep_apply list_replicate_split h (G.n + (G.n + 1)) (G.m + G.m)
  sep_apply list_replicate_split h G.n (G.n + 1)
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 (h + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n))
  sep_apply (congrArg (Assn.list h) (fillD_zero G.n)).symm
  sep_apply (congrArg (Assn.list (h + (G.n + (G.n + 1) + (G.m + G.m) + G.n))) (fillD_zero G.n)).symm
  sep_apply (congrArg (Assn.list (h + (G.n + (G.n + 1) + (G.m + G.m)))) (qcells_nil G.n)).symm
  have hnoff0 : padList (G.n + 1) (offsets 0 (fun _ => [])) = List.replicate (G.n + 1) 0 := by
    simp [padList, offsets, start, List.replicate_succ]
  sep_apply (congrArg (Assn.list (h + G.n)) hnoff0).symm
  sep_apply (congrArg (Assn.list (h + (G.n + (G.n + 1)))) (padList_nil (G.m + G.m))).symm
  sep_step -- m2 := mem[o + n]
  rw [hOn] at hm2; subst hm2
  sep_apply adj_eq o nb G.n (incNbrList G)
  have hf0 := length_fillD G.n 0
  sep_run -- noff, nlist, q, seen, np
  sep_for fun i =>
    ⟨[o, nb, G.n, mx, h, G.m + G.m, h + G.n, h + G.n + G.n + 1,
      h + G.n + G.n + 1 + (G.m + G.m), h + G.n + G.n + 1 + (G.m + G.m) + G.n,
      h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n, i, 0],
      i ≤ G.n ∧ (fillD G.n i).length = G.n,
      25 * (G.n - i) + (210 * G.n + 150 * G.m + 80),
      [Assn.adj o nb G.n (incNbrList G), Assn.list mx M,
       Assn.list h (fillD G.n i),
       Assn.list (h + G.n) (padList (G.n + 1) (offsets 0 (fun _ => []))),
       Assn.list (h + G.n + G.n + 1) (padList (G.m + G.m) []),
       Assn.list (h + G.n + G.n + 1 + (G.m + G.m)) (qcells G.n []),
       Assn.list (h + G.n + G.n + 1 + (G.m + G.m) + G.n) (fillD G.n i),
       (h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n) ↦ 0,
       Assn.tank (h + (G.n + (G.n + 1) + (G.m + G.m) + G.n + G.n + 1)) r]⟩
  · sep_run
    · exact fillD_succ G.n i
    · exact fillD_succ G.n i
    · exact length_fillD G.n _
  · clear hinv hinv_1
    have hfill_eq : fillD G.n G.n = List.replicate G.n G.n := by
      refine List.ext_getElem (by simp [fillD]) fun v hv _ => ?_
      simp only [length_fillD] at hv
      simp only [fillD, List.getElem_map, List.getElem_range, List.getElem_replicate, ite_pos' hv]
    rw [hfill_eq]
    sep_step from (G, M) -- c := loopP(...)
    sep_apply compOffAssn_intro (h := h) h_1 h_2
    have hq_blk : Assn.list (h + G.n + G.n + 1 + (G.m + G.m)) (qcells G.n Qs) ≤
        Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) G.n :=
      Assn.list_le_block (length_qcells G.n Qs)
    have hseen_blk : Assn.list (h + G.n + G.n + 1 + (G.m + G.m) + G.n) seen' ≤
        Assn.block (h + G.n + G.n + 1 + (G.m + G.m) + G.n) G.n :=
      Assn.list_le_block h_3
    have hnp_blk : ((h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n) ↦ start N c) ≤
        Assn.block (h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n) 1 := by
      have := Assn.list_le_block (a := h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n)
        (l := [start N c]) rfl
      simpa using this
    have hblk_join :
        Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) G.n *
          Assn.block (h + G.n + G.n + 1 + (G.m + G.m) + G.n) G.n *
          Assn.block (h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n) 1 =
        Assn.block (h + G.n + G.n + 1 + (G.m + G.m)) (G.n + G.n + 1) := by
      rw [← Assn.block_add,
        show h + G.n + G.n + 1 + (G.m + G.m) + G.n + G.n =
          h + G.n + G.n + 1 + (G.m + G.m) + (G.n + G.n) by wr_omega,
        ← Assn.block_add]
    sep_apply hq_blk
    sep_apply hseen_blk
    sep_apply hnp_blk
    sep_apply hblk_join
    sep_run
  · rw [compOffCost]; push_cast; wr_omega

/-! ### The module -/

/-- The components-off-a-set module: `compOffScan`, `compOffBfs`, `compOffLoop`, and `compOff`. -/
def compOffMod : Module String :=
  ⟨[("compOffScan", fun _ => compOffScan),
    ("compOffBfs", fun idx => compOffBfs (idx "compOffScan")),
    ("compOffLoop", fun idx => compOffLoop (idx "compOffBfs")),
    ("compOff", fun idx => compOff (idx "compOffLoop"))]⟩

theorem compOffMod_noRand : compOffMod.NoRand := by
  unfold compOffMod; wram_no_rand

end MinorDecomp.Wram
