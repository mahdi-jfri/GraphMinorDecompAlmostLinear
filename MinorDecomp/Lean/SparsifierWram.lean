module

public import MinorDecomp.Lean.Sparsifier
public import MinorDecomp.Wram.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time Nagamochi–Ibaraki `k`-sparsifier on a Word RAM (Korhonen, Lemma 3.7)

This file implements and verifies a deterministic Word-RAM algorithm for the Nagamochi–Ibaraki
`k`-sparsifier (`[NI92b]`, H. Nagamochi and T. Ibaraki, *Algorithmica* 7 (1992), 583–596,
Theorem 2.2; `[NI08]`, Section 2.2, Theorem 2.25; Korhonen, arXiv:2411.02658v1, Lemma 3.7,
`the:nispars`):

> Given a valid graph `G` (encoded as `G.encode`) and an integer `k`, compute in deterministic time
> `O(G.size + 1)` (independent of `k`) a simple spanning subgraph `G'` (`G'.encode`) such that
> `G.IsSparsifier k G'` and `G'.m ≤ k * G.n` (and `G'.m ≤ G.m`).

## Algorithm overview
1. Run `incBuild` and `simpleShadow` (`MinorDecomp/Wram/`) followed by `incBuild` on the simple
   shadow `G_s` (`G_s.IsSimple`, `G_s.n = G.n`, `G_s.adj = G.adj`, `G_s.m ≤ G.m`), in
   `O(G.size + 1)` time.
2. Run a maximum adjacency ordering (`[NI92b]`) on `G_s` using an `O(n)` array-backed doubly-linked
   bucket queue (`head`, `prev`, `next`, `key`, `vis`, plus a 2-word control pair `(outM, maxKey)`):
   * `niInit`: place all vertices `0, …, n - 1` into bucket `0` in `O(n)` time.
   * `niMoveBucket`: unlink an unvisited neighbour `v` from bucket `c` and push it to the front of
     bucket `c + 1` in `O(1)` time.
   * `niScan`: scan all neighbours `v` of the newly popped vertex `u`; for each unvisited `v`, emit
     `(u, v)` if `key[v] < k`, increment `key[v]`, move `v` to bucket `key[v] + 1`, and update
     `maxKey`, in `O(deg(u) + 1)` time.
   * `niMain`: pop `n` vertices in order of maximum `key` by decrementing `maxKey` across empty
     buckets (amortized `O(1)` per edge via potential `25 * maxKey`), calling `niScan` on each
     popped vertex.
3. By `Graph.isSparsifier_of_isMAO` and `Graph.maoSparsifier_m_le` (`MinorDecomp/Lean/Sparsifier.lean`),
   the emitted edges form a simple `k`-sparsifier `G'` of `G` with `G'.m ≤ k * G.n` and
   `G'.m ≤ G.m`, computed in `O(G.size + 1)` deterministic Word-RAM steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Simple-graph incidence list properties -/

private theorem dirIncidences_projNbr_nodup {G : Graph} (hG : G.IsSimple) :
    ((dirIncidences G).map fun t => (t.1, t.2.1)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  simp only [List.length_map, length_dirIncidences] at ha hb
  simp only [List.getElem_map] at heq
  have hget : ∀ i (hi : i < G.m + G.m),
      (dirIncidences G)[i]'(by rw [length_dirIncidences]; exact hi) =
      if i % 2 = 0 then
        ((G.edges.getD (i / 2) (0, 0)).1, (G.edges.getD (i / 2) (0, 0)).2, i / 2)
      else
        ((G.edges.getD (i / 2) (0, 0)).2, (G.edges.getD (i / 2) (0, 0)).1, i / 2) := by
    intro i hi
    have h1 := List.getD_eq_getElem (dirIncidences G) (0, 0, 0)
      (by rw [length_dirIncidences]; exact hi)
    rw [← h1]
    by_cases hev : i % 2 = 0
    · rw [ite_eq_left hev]
      have hdiv : i = i / 2 + i / 2 := by wr_omega
      conv_lhs => rw [hdiv]
      exact dirIncidences_getD_even G (by wr_omega)
    · rw [ite_eq_right hev]
      have hdiv : i = i / 2 + i / 2 + 1 := by wr_omega
      conv_lhs => rw [hdiv]
      exact dirIncidences_getD_odd G (by wr_omega)
  have hga := hget a ha
  have hgb := hget b hb
  rw [hga, hgb] at heq
  have hja : a / 2 < G.m := by wr_omega
  have hjb : b / 2 < G.m := by wr_omega
  have hea_eq : G.edges.getD (a / 2) (0, 0) = G.edges[a / 2]'hja :=
    List.getD_eq_getElem _ _ hja
  have heb_eq : G.edges.getD (b / 2) (0, 0) = G.edges[b / 2]'hjb :=
    List.getD_eq_getElem _ _ hjb
  have hsym : s((G.edges[a / 2]'hja).1, (G.edges[a / 2]'hja).2) =
      s((G.edges[b / 2]'hjb).1, (G.edges[b / 2]'hjb).2) := by
    rw [← hea_eq, ← heb_eq]
    by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0 <;>
      simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
    · rw [heq.1, heq.2]
    · rw [heq.1, heq.2]; exact Sym2.eq_swap
    · rw [heq.1, heq.2]; exact Sym2.eq_swap
    · rw [heq.1, heq.2]
  have hnd_e := List.nodup_iff_injective_getElem.mp hG.2.2
  have hdiv_eq : a / 2 = b / 2 := by
    have h := hnd_e (a₁ := ⟨a / 2, by simpa [Graph.m] using hja⟩)
      (a₂ := ⟨b / 2, by simpa [Graph.m] using hjb⟩) (by simp only [List.getElem_map]; exact hsym)
    exact congrArg Fin.val h
  have hloop : (G.edges.getD (a / 2) (0, 0)).1 ≠ (G.edges.getD (a / 2) (0, 0)).2 := by
    rw [hea_eq]; exact hG.2.1 _ (List.getElem_mem hja)
  rw [hdiv_eq] at heq hloop
  apply Fin.ext; dsimp only
  by_cases h1 : a % 2 = 0 <;> by_cases h2 : b % 2 = 0 <;>
    simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
  · wr_omega
  · exact (hloop heq.1).elim
  · exact (hloop heq.1.symm).elim
  · wr_omega

private theorem incNbrList_nodup_of_isSimple {G : Graph} (hG : G.IsSimple) (u : ℕ) :
    (incNbrList G u).Nodup := by
  have hnd := (dirIncidences_projNbr_nodup hG)
  have hsub : ((dirIncidences G).filter fun t => t.1 = u).Sublist (dirIncidences G) :=
    List.filter_sublist
  have hnd2 : (((dirIncidences G).filter fun t => t.1 = u).map fun t => (t.1, t.2.1)).Nodup :=
    hnd.sublist (hsub.map _)
  have heq : incNbrList G u =
      (((dirIncidences G).filter fun t => t.1 = u).map fun t => (t.1, t.2.1)).map Prod.snd := by
    simp [incNbrList, incidences, List.map_map]
  rw [heq]
  refine hnd2.map_on ?_
  intro p₁ hp₁ p₂ hp₂ hsnd
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp₁ hp₂
  obtain ⟨t₁, ⟨_, ht₁⟩, rfl⟩ := hp₁
  obtain ⟨t₂, ⟨_, ht₂⟩, rfl⟩ := hp₂
  exact Prod.ext (ht₁.trans ht₂.symm) hsnd

private theorem mem_incNbrList_iff_adj_of_isSimple {G : Graph} (hG : G.IsSimple) {u v : ℕ} :
    v ∈ incNbrList G u ↔ G.adj.Adj u v := by
  rw [adj_iff_mem_incNbrList]
  refine ⟨fun hv => ⟨?_, hv⟩, fun h => h.2⟩
  intro heq; subst heq
  obtain ⟨e, he, hje⟩ := mem_incNbrList_iff.mp hv
  rcases hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hG.2.1 e he (by wr_omega)
  · exact hG.2.1 e he (by wr_omega)

/-! ## Pure doubly-linked bucket queue model and operations -/

/-- Pure invariant for an array-backed doubly-linked bucket queue on `n` vertices (`0, …, n - 1`)
with sentinel `n` for null pointers and bucket lists `bkt c` (`c < n`). -/
structure BucketInv (n : ℕ) (head prev next : List ℕ) (bkt : ℕ → List ℕ) : Prop where
  head_len : head.length = n
  prev_len : prev.length = n
  next_len : next.length = n
  bkt_nodup : ∀ c < n, (bkt c).Nodup
  bkt_lt : ∀ c < n, ∀ v ∈ bkt c, v < n
  bkt_disj : ∀ c₁ < n, ∀ c₂ < n, c₁ ≠ c₂ → ∀ v, v ∈ bkt c₁ → v ∉ bkt c₂
  head_eq : ∀ c < n, head.getD c 0 = (bkt c).headD n
  prev_eq : ∀ c < n, ∀ (i : ℕ) (hi : i < (bkt c).length),
    prev.getD ((bkt c)[i]'hi) 0 = if _ : i = 0 then n else (bkt c)[i - 1]'(by wr_omega)
  next_eq : ∀ c < n, ∀ (i : ℕ) (hi : i < (bkt c).length),
    next.getD ((bkt c)[i]'hi) 0 = if h1 : i + 1 < (bkt c).length then (bkt c)[i + 1]'h1 else n

private lemma list_getD_set_eq {xs : List ℕ} {i v : ℕ} (hi : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma list_getD_set_ne {xs : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
      List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Initial `head` array after `i` steps of `niInit` (`n ≥ 1`). -/
def niInitHead (n i : ℕ) : List ℕ :=
  (List.range n).map fun j => if j < i then (if j = 0 then 0 else n) else 0

/-- Initial `prev` array after `i` steps of `niInit` (`n ≥ 1`). -/
def niInitPrev (n i : ℕ) : List ℕ :=
  (List.range n).map fun j => if j < i then (if j = 0 then n else j - 1) else 0

/-- Initial `next` array after `i` steps of `niInit` (`n ≥ 1`). -/
def niInitNext (n i : ℕ) : List ℕ :=
  (List.range n).map fun j => if j < i then (if j + 1 < n then j + 1 else n) else 0

/-- Initial bucket assignment: all `0, …, n - 1` in bucket `0`, all other buckets empty. -/
def niInitBkt (n : ℕ) : ℕ → List ℕ :=
  fun c => if c = 0 then List.range n else []

private lemma length_niInitHead (n i : ℕ) : (niInitHead n i).length = n := by simp [niInitHead]
private lemma length_niInitPrev (n i : ℕ) : (niInitPrev n i).length = n := by simp [niInitPrev]
private lemma length_niInitNext (n i : ℕ) : (niInitNext n i).length = n := by simp [niInitNext]

private lemma niInitHead_zero (n : ℕ) : niInitHead n 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp [niInitHead]) fun j hj _ => by simp [niInitHead]

private lemma niInitPrev_zero (n : ℕ) : niInitPrev n 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp [niInitPrev]) fun j hj _ => by simp [niInitPrev]

private lemma niInitNext_zero (n : ℕ) : niInitNext n 0 = List.replicate n 0 := by
  refine List.ext_getElem (by simp [niInitNext]) fun j hj _ => by simp [niInitNext]

private lemma niInitHead_set {n i : ℕ} (_hi : i < n) :
    (niInitHead n i).set i (if i = 0 then 0 else n) = niInitHead n (i + 1) := by
  refine List.ext_getElem (by simp [niInitHead]) fun j hj _ => ?_
  simp only [List.length_set, length_niInitHead] at hj
  simp only [niInitHead, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases hlt : j < i
    · have : j < i + 1 := by wr_omega
      simp [hlt, this]
    · have : ¬ j < i + 1 := by wr_omega
      simp [hlt, this]

private lemma niInitPrev_set {n i : ℕ} (_hi : i < n) :
    (niInitPrev n i).set i (if i = 0 then n else i - 1) = niInitPrev n (i + 1) := by
  refine List.ext_getElem (by simp [niInitPrev]) fun j hj _ => ?_
  simp only [List.length_set, length_niInitPrev] at hj
  simp only [niInitPrev, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases hlt : j < i
    · have : j < i + 1 := by wr_omega
      simp [hlt, this]
    · have : ¬ j < i + 1 := by wr_omega
      simp [hlt, this]

private lemma niInitNext_set {n i : ℕ} (_hi : i < n) :
    (niInitNext n i).set i (if i + 1 < n then i + 1 else n) = niInitNext n (i + 1) := by
  refine List.ext_getElem (by simp [niInitNext]) fun j hj _ => ?_
  simp only [List.length_set, length_niInitNext] at hj
  simp only [niInitNext, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases hlt : j < i
    · have : j < i + 1 := by wr_omega
      simp [hlt, this]
    · have : ¬ j < i + 1 := by wr_omega
      simp [hlt, this]

private theorem bucketInv_init {n : ℕ} (hn : 0 < n) :
    BucketInv n (niInitHead n n) (niInitPrev n n) (niInitNext n n) (niInitBkt n) := by
  refine ⟨length_niInitHead n n, length_niInitPrev n n, length_niInitNext n n,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _; simp only [niInitBkt]; split_ifs
    · exact List.nodup_range
    · exact List.nodup_nil
  · intro c _ v hv; simp only [niInitBkt] at hv; split_ifs at hv
    · exact List.mem_range.mp hv
    · cases hv
  · intro c₁ _ c₂ _ hne v hv1 hv2
    simp only [niInitBkt] at hv1 hv2
    by_cases h1 : c₁ = 0 <;> by_cases h2 : c₂ = 0 <;> simp only [h1, h2, ↓reduceIte] at hv1 hv2
    · exact hne (h1.trans h2.symm)
    · cases hv2
    · cases hv1
    · cases hv1
  · intro c hc
    rw [List.getD_eq_getElem _ _ (by rw [length_niInitHead]; exact hc)]
    simp only [niInitHead, List.getElem_map, List.getElem_range, hc, ↓reduceIte, niInitBkt]
    by_cases h0 : c = 0
    · subst h0; simp only [↓reduceIte]
      cases n with
      | zero => wr_omega
      | succ m =>
        have : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
        rw [this]; rfl
    · simp [h0]
  · intro c _ i hi
    simp only [niInitBkt] at hi ⊢
    by_cases h0 : c = 0
    · subst h0; simp only [↓reduceIte] at hi ⊢
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by rw [length_niInitPrev]; exact hi')]
      simp only [niInitPrev, List.getElem_map, List.getElem_range, hi', ↓reduceIte]
      split_ifs <;> rfl
    · simp [h0] at hi
  · intro c _ i hi
    simp only [niInitBkt] at hi ⊢
    by_cases h0 : c = 0
    · subst h0; simp only [↓reduceIte] at hi ⊢
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_range, List.length_range]
      rw [List.getD_eq_getElem _ _ (by rw [length_niInitNext]; exact hi')]
      simp only [niInitNext, List.getElem_map, List.getElem_range, hi', ↓reduceIte]
      split_ifs <;> rfl
    · simp [h0] at hi

/-- Pure pop of the head of bucket `c` (`bkt c = u :: rest`). -/
private theorem bucketInv_pop {n c u : ℕ} {rest : List ℕ} {head prev next : List ℕ}
    {bkt : ℕ → List ℕ} (hinv : BucketInv n head prev next bkt)
    (hc : c < n) (hbkt : bkt c = u :: rest) :
    let nx := next.getD u 0
    let head' := head.set c nx
    let prev' := if nx < n then prev.set nx n else prev
    let bkt' := fun d => if d = c then rest else bkt d
    head.getD c 0 = u ∧
    nx = rest.headD n ∧
    (nx < n ↔ rest ≠ []) ∧
    BucketInv n head' prev' next bkt' := by
  have hu_lt : u < n := hinv.bkt_lt c hc u (by rw [hbkt]; exact List.mem_cons_self)
  have hnd_c : (u :: rest).Nodup := hbkt ▸ hinv.bkt_nodup c hc
  have hhead_c : head.getD c 0 = u := by rw [hinv.head_eq c hc, hbkt]; rfl
  have hnx_eq : next.getD u 0 = rest.headD n := by
    have h0 : 0 < (bkt c).length := by rw [hbkt]; simp
    have h := hinv.next_eq c hc 0 h0
    have hget0 : (bkt c)[0]'h0 = u := by simp [hbkt]
    rw [hget0] at h
    rw [h]
    cases rest with
    | nil => simp [hbkt]
    | cons a l => simp [hbkt]
  have hnx_iff : next.getD u 0 < n ↔ rest ≠ [] := by
    rw [hnx_eq]
    cases rest with
    | nil => simp
    | cons a l =>
      simp only [List.headD_cons, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      exact hinv.bkt_lt c hc a (by rw [hbkt]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hhead_c, hnx_eq, hnx_iff, ?_⟩
  refine ⟨by simp [hinv.head_len], by split_ifs <;> simp [hinv.prev_len], hinv.next_len,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte]; exact (List.nodup_cons.mp hnd_c).2
    · simp only [ite_eq_right hdc]; exact hinv.bkt_nodup d hd
  · intro d hd v hv; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hv
      exact hinv.bkt_lt d hd v (by rw [hbkt]; exact List.mem_cons_of_mem _ hv)
    · simp only [ite_eq_right hdc] at hv; exact hinv.bkt_lt d hd v hv
  · intro c₁ hc₁ c₂ hc₂ hne v hv1 hv2
    have h1 : v ∈ bkt c₁ := by
      by_cases h : c₁ = c
      · subst h; simp only [↓reduceIte] at hv1; rw [hbkt]; exact List.mem_cons_of_mem _ hv1
      · simp only [ite_eq_right h] at hv1; exact hv1
    have h2 : v ∈ bkt c₂ := by
      by_cases h : c₂ = c
      · subst h; simp only [↓reduceIte] at hv2; rw [hbkt]; exact List.mem_cons_of_mem _ hv2
      · simp only [ite_eq_right h] at hv2; exact hv2
    exact hinv.bkt_disj c₁ hc₁ c₂ hc₂ hne v h1 h2
  · intro d hd; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte]
      rw [list_getD_set_eq (by rw [hinv.head_len]; exact hd), hnx_eq]
    · simp only [ite_eq_right hdc]
      rw [list_getD_set_ne (Ne.symm hdc), hinv.head_eq d hd]
  · intro d hd i hi
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      cases rest with
      | nil => cases hi
      | cons a l =>
        have ha_lt : a < n := hinv.bkt_lt d hd a (by rw [hbkt]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hnx_a : next.getD u 0 = a := by rw [hnx_eq]; rfl
        rw [hnx_a, ite_eq_left ha_lt]
        by_cases hi0 : i = 0
        · subst hi0; simp only [List.getElem_cons_zero, ↓reduceDIte]
          exact list_getD_set_eq (by rw [hinv.prev_len]; exact ha_lt)
        · simp only [dite_eq_right hi0]
          have hne_a : a ≠ (a :: l)[i]'hi := by
            intro heq
            have hnd' := List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2
            have : (a :: l)[i]'hi ∈ l := by
              cases i with
              | zero => wr_omega
              | succ j => exact List.getElem_mem _
            exact hnd'.1 (heq ▸ this)
          rw [list_getD_set_ne hne_a]
          have hi1 : i + 1 < (bkt d).length := by rw [hbkt]; simp only [List.length_cons] at hi ⊢; wr_omega
          have hprev := hinv.prev_eq d hd (i + 1) hi1
          have hget1 : (bkt d)[i + 1]'hi1 = (a :: l)[i]'hi := by simp [hbkt]
          have hget2 : (bkt d)[i]'(by wr_omega) = (a :: l)[i - 1]'(by wr_omega) := by
            cases i with
            | zero => wr_omega
            | succ j => simp [hbkt]
          rw [hget1] at hprev
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hprev
          rw [hprev, hget2]
    · simp only [ite_eq_right hdc] at hi ⊢
      by_cases hnx_lt : next.getD u 0 < n
      · rw [ite_eq_left hnx_lt]
        have hnx_mem_c : next.getD u 0 ∈ bkt c := by
          rw [hbkt, hnx_eq]
          cases rest with
          | nil => rw [hnx_eq] at hnx_lt; simp at hnx_lt
          | cons a l => exact List.mem_cons_of_mem _ List.mem_cons_self
        have hne : next.getD u 0 ≠ (bkt d)[i]'hi := fun heq =>
          hinv.bkt_disj c hc d hd (Ne.symm hdc) _ hnx_mem_c (heq ▸ List.getElem_mem hi)
        rw [list_getD_set_ne hne]
        exact hinv.prev_eq d hd i hi
      · rw [ite_eq_right hnx_lt]; exact hinv.prev_eq d hd i hi
  · intro d hd i hi
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      have hi1 : i + 1 < (bkt d).length := by rw [hbkt]; simp only [List.length_cons]; wr_omega
      have hnext := hinv.next_eq d hd (i + 1) hi1
      have hget1 : (bkt d)[i + 1]'hi1 = rest[i]'hi := by simp [hbkt]
      rw [hget1] at hnext
      rw [hnext]
      by_cases h1 : i + 1 < rest.length
      · have h2 : i + 1 + 1 < (bkt d).length := by rw [hbkt]; simp only [List.length_cons]; wr_omega
        have hget2 : (bkt d)[i + 1 + 1]'h2 = rest[i + 1]'h1 := by simp [hbkt]
        simp only [h1, h2, ↓reduceDIte, hget2]
      · have h2 : ¬ i + 1 + 1 < (bkt d).length := by rw [hbkt]; simp only [List.length_cons]; wr_omega
        simp only [h1, h2, ↓reduceDIte]
    · simp only [ite_eq_right hdc] at hi ⊢; exact hinv.next_eq d hd i hi

/-- Pure unlink of an element `v ∈ bkt c` from bucket `c` (`c < n`). -/
private theorem bucketInv_erase {n c v : ℕ} {head prev next : List ℕ}
    {bkt : ℕ → List ℕ} (hinv : BucketInv n head prev next bkt)
    (hc : c < n) (hv : v ∈ bkt c) :
    let pv := prev.getD v 0
    let nv := next.getD v 0
    let head' := if pv < n then head else head.set c nv
    let next' := if pv < n then next.set pv nv else next
    let prev' := if nv < n then prev.set nv pv else prev
    let bkt' := fun d => if d = c then (bkt c).erase v else bkt d
    (∀ d < n, v ∉ bkt' d) ∧
    (∀ w, w ∈ bkt' c ↔ w ∈ bkt c ∧ w ≠ v) ∧
    BucketInv n head' prev' next' bkt' := by
  have hnd_c := hinv.bkt_nodup c hc
  obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
  have hv_lt : v < n := hinv.bkt_lt c hc v hv
  have hpv_eq : prev.getD v 0 = if _ : k = 0 then n else (bkt c)[k - 1]'(by wr_omega) := by
    rw [← hvk]; exact hinv.prev_eq c hc k hk
  have hnv_eq : next.getD v 0 = if h1 : k + 1 < (bkt c).length then (bkt c)[k + 1]'h1 else n := by
    rw [← hvk]; exact hinv.next_eq c hc k hk
  -- Express `bkt c` as `L₁ ++ v :: L₂` where `L₁ = (bkt c).take k` and `L₂ = (bkt c).drop (k + 1)`.
  let L₁ := (bkt c).take k
  let L₂ := (bkt c).drop (k + 1)
  have hsplit : bkt c = L₁ ++ v :: L₂ := by
    have h1 := List.take_append_drop k (bkt c)
    have h2 : (bkt c).drop k = v :: L₂ := by
      rw [← hvk, List.drop_eq_getElem_cons hk]
    rw [← h2]; exact h1.symm
  have hL1_len : L₁.length = k := List.length_take_of_le (by wr_omega)
  have hL2_len : L₂.length = (bkt c).length - (k + 1) := List.length_drop
  have hv_not_L1 : v ∉ L₁ := by
    intro hmem
    have hnd' := hsplit ▸ hnd_c
    rw [List.nodup_append] at hnd'
    exact hnd'.2.2 v hmem v List.mem_cons_self rfl
  have herase_eq : (bkt c).erase v = L₁ ++ L₂ := by
    rw [hsplit, List.erase_append_right _ hv_not_L1, List.erase_cons_head]
  have hmem_erase : ∀ w, w ∈ (bkt c).erase v ↔ w ∈ bkt c ∧ w ≠ v := by
    intro w
    have hnd' := hsplit ▸ hnd_c
    rw [List.nodup_append, List.nodup_cons] at hnd'
    rw [herase_eq, hsplit, List.mem_append, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨Or.inl h, fun heq => hv_not_L1 (heq ▸ h)⟩
      · exact ⟨Or.inr (Or.inr h), fun heq => hnd'.2.1.1 (heq ▸ h)⟩
    · rintro ⟨h | rfl | h, hne⟩
      · exact Or.inl h
      · exact (hne rfl).elim
      · exact Or.inr h
  have hv_not_bkt' : ∀ d < n, v ∉ (if d = c then (bkt c).erase v else bkt d) := by
    intro d hd
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte, hmem_erase]; intro h; exact h.2 rfl
    · simp only [ite_eq_right hdc]; exact hinv.bkt_disj c hc d hd (Ne.symm hdc) v hv
  refine ⟨hv_not_bkt', fun w => by simp [hmem_erase], ?_⟩
  have hlen_er : ((bkt c).erase v).length = (bkt c).length - 1 := by
    rw [herase_eq, List.length_append, hL1_len, hL2_len]; wr_omega
  have hget_er_lt : ∀ (i : ℕ) (hi : i < k),
      ((bkt c).erase v)[i]'(by wr_omega) = (bkt c)[i]'(by wr_omega) := by
    intro i hi
    have h1 : (L₁ ++ L₂)[i]'(by rw [List.length_append, hL1_len, hL2_len]; wr_omega) = L₁[i]'(by wr_omega) :=
      List.getElem_append_left (by wr_omega)
    simpa [herase_eq, L₁] using h1
  have hget_er_ge : ∀ (i : ℕ) (hi : k ≤ i) (hi2 : i < ((bkt c).erase v).length),
      ((bkt c).erase v)[i]'hi2 = (bkt c)[i + 1]'(by wr_omega) := by
    intro i hi hi2
    have h1 : (L₁ ++ L₂)[i]'(by simpa [herase_eq] using hi2) = L₂[i - k]'(by rw [hL2_len]; wr_omega) := by
      have h1' : (L₁ ++ L₂)[i]'(by simpa [herase_eq] using hi2) =
          L₂[i - L₁.length]'(by rw [hL1_len, hL2_len]; wr_omega) :=
        List.getElem_append_right (by rw [hL1_len]; exact hi)
      simpa [hL1_len] using h1'
    have h2 : L₂[i - k]'(by rw [hL2_len]; wr_omega) = (bkt c)[k + 1 + (i - k)]'(by wr_omega) :=
      List.getElem_drop
    have h3 : (bkt c)[k + 1 + (i - k)]'(by wr_omega) = (bkt c)[i + 1]'(by wr_omega) := by
      congr 1; wr_omega
    simpa [herase_eq] using h1.trans (h2.trans h3)
  have hnd_inj := List.nodup_iff_injective_getElem.mp hnd_c
  -- Case properties of `pv` and `nv`:
  have hpv_lt_iff : prev.getD v 0 < n ↔ k ≠ 0 := by
    rw [hpv_eq]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceDIte, ne_eq, not_false_eq_true, iff_true]
      exact hinv.bkt_lt c hc _ (List.getElem_mem _)
  have hnv_lt_iff : next.getD v 0 < n ↔ k + 1 < (bkt c).length := by
    rw [hnv_eq]
    by_cases hk1 : k + 1 < (bkt c).length
    · simp only [hk1, ↓reduceDIte, iff_true]
      exact hinv.bkt_lt c hc _ (List.getElem_mem _)
    · simp [hk1]
  refine ⟨by split_ifs <;> simp [hinv.head_len], by split_ifs <;> simp [hinv.prev_len],
    by split_ifs <;> simp [hinv.next_len], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte]; exact hnd_c.erase v
    · simp only [ite_eq_right hdc]; exact hinv.bkt_nodup d hd
  · intro d hd w hw; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte, hmem_erase] at hw; exact hinv.bkt_lt d hd w hw.1
    · simp only [ite_eq_right hdc] at hw; exact hinv.bkt_lt d hd w hw
  · intro c₁ hc₁ c₂ hc₂ hne w hw1 hw2
    have h1 : w ∈ bkt c₁ := by
      by_cases h : c₁ = c
      · subst h; simp only [↓reduceIte, hmem_erase] at hw1; exact hw1.1
      · simp only [ite_eq_right h] at hw1; exact hw1
    have h2 : w ∈ bkt c₂ := by
      by_cases h : c₂ = c
      · subst h; simp only [↓reduceIte, hmem_erase] at hw2; exact hw2.1
      · simp only [ite_eq_right h] at hw2; exact hw2
    exact hinv.bkt_disj c₁ hc₁ c₂ hc₂ hne w h1 h2
  · -- `head_eq`
    intro d hd
    by_cases hpv : prev.getD v 0 < n
    · rw [ite_eq_left hpv, hinv.head_eq d hd]
      have hk0 : k ≠ 0 := hpv_lt_iff.mp hpv
      by_cases hdc : d = c
      · subst hdc; simp only [↓reduceIte]
        rw [herase_eq, hsplit]
        cases hL : L₁ with
        | nil => exfalso; have := congrArg List.length hL; rw [hL1_len] at this; exact hk0 this
        | cons a l => simp
      · simp only [ite_eq_right hdc]
    · rw [ite_eq_right hpv]
      have hk0 : k = 0 := by_contra fun h => hpv (hpv_lt_iff.mpr h)
      by_cases hdc : d = c
      · subst hdc; simp only [↓reduceIte]
        rw [list_getD_set_eq (by rw [hinv.head_len]; exact hd), hnv_eq, herase_eq]
        have hL1_nil : L₁ = [] := List.eq_nil_of_length_eq_zero (by rw [hL1_len, hk0])
        rw [hL1_nil, List.nil_append]
        by_cases hk1 : k + 1 < (bkt d).length
        · simp only [hk1, ↓reduceDIte]
          have hL2_ne : L₂ = (bkt d)[k + 1]'hk1 :: (bkt d).drop (k + 2) :=
            List.drop_eq_getElem_cons hk1
          rw [hL2_ne]; rfl
        · simp only [hk1, ↓reduceDIte]
          have hL2_nil : L₂ = [] := List.eq_nil_of_length_eq_zero (by rw [hL2_len]; wr_omega)
          rw [hL2_nil]; rfl
      · simp only [ite_eq_right hdc]
        rw [list_getD_set_ne (Ne.symm hdc), hinv.head_eq d hd]
  · -- `prev_eq`
    intro d hd i hi
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      by_cases hlt : i < k
      · rw [hget_er_lt i hlt]
        have hne_nv : next.getD v 0 ≠ (bkt d)[i]'(by wr_omega) := by
          rw [hnv_eq]
          by_cases hk1 : k + 1 < (bkt d).length
          · simp only [hk1, ↓reduceDIte]
            intro heq
            have h := congrArg Fin.val (hnd_inj (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨i, by wr_omega⟩) heq)
            dsimp only at h; wr_omega
          · simp only [hk1, ↓reduceDIte]
            exact Ne.symm (Nat.ne_of_lt (hinv.bkt_lt d hd _ (List.getElem_mem _)))
        have hprev_eq' : (if next.getD v 0 < n then prev.set (next.getD v 0) (prev.getD v 0) else prev).getD
            ((bkt d)[i]'(by wr_omega)) 0 = prev.getD ((bkt d)[i]'(by wr_omega)) 0 := by
          split_ifs
          · exact list_getD_set_ne hne_nv
          · rfl
        rw [hprev_eq', hinv.prev_eq d hd i (by wr_omega)]
        by_cases hi0 : i = 0
        · simp [hi0]
        · simp only [dite_eq_right hi0]; exact (hget_er_lt (i - 1) (by wr_omega)).symm
      · have hge : k ≤ i := by wr_omega
        rw [hget_er_ge i hge hi]
        by_cases hik : i = k
        · subst hik
          have hk1 : i + 1 < (bkt d).length := by wr_omega
          have hnv_val : next.getD v 0 = (bkt d)[i + 1]'hk1 := by rw [hnv_eq, dite_eq_left hk1]
          have hnv_lt : next.getD v 0 < n := hnv_lt_iff.mpr hk1
          rw [ite_eq_left hnv_lt, hnv_val,
            list_getD_set_eq (by rw [hinv.prev_len]; exact hinv.bkt_lt d hd _ (List.getElem_mem _)), hpv_eq]
          by_cases hi0 : i = 0
          · simp [hi0]
          · simp only [dite_eq_right hi0]; exact (hget_er_lt (i - 1) (by wr_omega)).symm
        · have hgt : k < i := by wr_omega
          have hne_nv : next.getD v 0 ≠ (bkt d)[i + 1]'(by wr_omega) := by
            rw [hnv_eq]
            by_cases hk1 : k + 1 < (bkt d).length
            · simp only [hk1, ↓reduceDIte]
              intro heq
              have h := congrArg Fin.val (hnd_inj (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨i + 1, by wr_omega⟩) heq)
              dsimp only at h; wr_omega
            · wr_omega
          have hprev_eq' : (if next.getD v 0 < n then prev.set (next.getD v 0) (prev.getD v 0) else prev).getD
              ((bkt d)[i + 1]'(by wr_omega)) 0 = prev.getD ((bkt d)[i + 1]'(by wr_omega)) 0 := by
            split_ifs
            · exact list_getD_set_ne hne_nv
            · rfl
          rw [hprev_eq', hinv.prev_eq d hd (i + 1) (by wr_omega)]
          have hi0 : i ≠ 0 := by wr_omega
          have hi10 : i + 1 ≠ 0 := by wr_omega
          simp only [dite_eq_right hi0, dite_eq_right hi10, Nat.add_sub_cancel]
          have hge1 : k ≤ i - 1 := by wr_omega
          rw [hget_er_ge (i - 1) hge1 (by wr_omega)]
          congr 1; wr_omega
    · simp only [ite_eq_right hdc] at hi ⊢
      by_cases hnv : next.getD v 0 < n
      · rw [ite_eq_left hnv]
        have hk1 : k + 1 < (bkt c).length := hnv_lt_iff.mp hnv
        have hnv_mem : next.getD v 0 ∈ bkt c := by
          rw [hnv_eq, dite_eq_left hk1]; exact List.getElem_mem hk1
        have hne : next.getD v 0 ≠ (bkt d)[i]'hi := fun heq =>
          hinv.bkt_disj c hc d hd (Ne.symm hdc) _ hnv_mem (heq ▸ List.getElem_mem hi)
        rw [list_getD_set_ne hne]; exact hinv.prev_eq d hd i hi
      · rw [ite_eq_right hnv]; exact hinv.prev_eq d hd i hi
  · -- `next_eq`
    intro d hd i hi
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      by_cases hlt : i < k
      · rw [hget_er_lt i hlt]
        by_cases hik : i + 1 = k
        · have hk0 : k ≠ 0 := by wr_omega
          have hpv_lt : prev.getD v 0 < n := hpv_lt_iff.mpr hk0
          have hpv_val : prev.getD v 0 = (bkt d)[i]'(by wr_omega) := by
            rw [hpv_eq, dite_eq_right hk0]; congr 1; wr_omega
          rw [ite_eq_left hpv_lt, hpv_val,
            list_getD_set_eq (by rw [hinv.next_len]; exact hinv.bkt_lt d hd _ (List.getElem_mem _)), hnv_eq]
          by_cases hk1 : k + 1 < (bkt d).length
          · have hi1 : i + 1 < ((bkt d).erase v).length := by wr_omega
            simp only [hk1, hi1, ↓reduceDIte]
            rw [hget_er_ge (i + 1) (by wr_omega) hi1]
            congr 1; wr_omega
          · have hi1 : ¬ i + 1 < ((bkt d).erase v).length := by wr_omega
            simp only [hk1, hi1, ↓reduceDIte]
        · have hlt1 : i + 1 < k := by wr_omega
          have hne_pv : prev.getD v 0 ≠ (bkt d)[i]'(by wr_omega) := by
            rw [hpv_eq]
            by_cases hk0 : k = 0
            · wr_omega
            · simp only [dite_eq_right hk0]
              intro heq
              have h := congrArg Fin.val (hnd_inj (a₁ := ⟨k - 1, by wr_omega⟩) (a₂ := ⟨i, by wr_omega⟩) heq)
              dsimp only at h; wr_omega
          have hnext_eq' : (if prev.getD v 0 < n then next.set (prev.getD v 0) (next.getD v 0) else next).getD
              ((bkt d)[i]'(by wr_omega)) 0 = next.getD ((bkt d)[i]'(by wr_omega)) 0 := by
            split_ifs
            · exact list_getD_set_ne hne_pv
            · rfl
          rw [hnext_eq', hinv.next_eq d hd i (by wr_omega)]
          have hi1 : i + 1 < ((bkt d).erase v).length := by wr_omega
          have hi1' : i + 1 < (bkt d).length := by wr_omega
          simp only [hi1, hi1', ↓reduceDIte]
          exact (hget_er_lt (i + 1) hlt1).symm
      · have hge : k ≤ i := by wr_omega
        rw [hget_er_ge i hge hi]
        have hne_pv : prev.getD v 0 ≠ (bkt d)[i + 1]'(by wr_omega) := by
          rw [hpv_eq]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte]
            exact Ne.symm (Nat.ne_of_lt (hinv.bkt_lt d hd _ (List.getElem_mem _)))
          · simp only [dite_eq_right hk0]
            intro heq
            have h := congrArg Fin.val (hnd_inj (a₁ := ⟨k - 1, by wr_omega⟩) (a₂ := ⟨i + 1, by wr_omega⟩) heq)
            dsimp only at h; wr_omega
        have hnext_eq' : (if prev.getD v 0 < n then next.set (prev.getD v 0) (next.getD v 0) else next).getD
            ((bkt d)[i + 1]'(by wr_omega)) 0 = next.getD ((bkt d)[i + 1]'(by wr_omega)) 0 := by
          split_ifs
          · exact list_getD_set_ne hne_pv
          · rfl
        rw [hnext_eq', hinv.next_eq d hd (i + 1) (by wr_omega)]
        by_cases hi1 : i + 1 < ((bkt d).erase v).length
        · have hi2 : i + 1 + 1 < (bkt d).length := by wr_omega
          simp only [hi1, hi2, ↓reduceDIte]
          exact (hget_er_ge (i + 1) (by wr_omega) hi1).symm
        · have hi2 : ¬ i + 1 + 1 < (bkt d).length := by wr_omega
          simp only [hi1, hi2, ↓reduceDIte]
    · simp only [ite_eq_right hdc] at hi ⊢
      by_cases hpv : prev.getD v 0 < n
      · rw [ite_eq_left hpv]
        have hk0 : k ≠ 0 := hpv_lt_iff.mp hpv
        have hpv_mem : prev.getD v 0 ∈ bkt c := by
          rw [hpv_eq, dite_eq_right hk0]; exact List.getElem_mem _
        have hne : prev.getD v 0 ≠ (bkt d)[i]'hi := fun heq =>
          hinv.bkt_disj c hc d hd (Ne.symm hdc) _ hpv_mem (heq ▸ List.getElem_mem hi)
        rw [list_getD_set_ne hne]; exact hinv.next_eq d hd i hi
      · rw [ite_eq_right hpv]; exact hinv.next_eq d hd i hi

/-- Pure push of an absent vertex `v < n` onto the front of bucket `c1 < n`. -/
private theorem bucketInv_push {n c1 v : ℕ} {head prev next : List ℕ}
    {bkt : ℕ → List ℕ} (hinv : BucketInv n head prev next bkt)
    (hc1 : c1 < n) (hv_lt : v < n) (hv_not : ∀ d < n, v ∉ bkt d) :
    let old := head.getD c1 0
    let prev1 := prev.set v n
    let next' := next.set v old
    let prev' := if old < n then prev1.set old v else prev1
    let head' := head.set c1 v
    let bkt' := fun d => if d = c1 then v :: bkt c1 else bkt d
    BucketInv n head' prev' next' bkt' := by
  have hold_eq : head.getD c1 0 = (bkt c1).headD n := hinv.head_eq c1 hc1
  refine ⟨by simp [hinv.head_len], by split_ifs <;> simp [hinv.prev_len], by simp [hinv.next_len],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; by_cases hdc : d = c1
    · subst hdc; simp only [↓reduceIte]; exact List.nodup_cons.mpr ⟨hv_not d hd, hinv.bkt_nodup d hd⟩
    · simp only [ite_eq_right hdc]; exact hinv.bkt_nodup d hd
  · intro d hd w hw; by_cases hdc : d = c1
    · subst hdc; simp only [↓reduceIte, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hv_lt
      · exact hinv.bkt_lt d hd w hw'
    · simp only [ite_eq_right hdc] at hw; exact hinv.bkt_lt d hd w hw
  · intro d₁ hd₁ d₂ hd₂ hne w hw1 hw2
    by_cases h1 : d₁ = c1
    · subst h1; simp only [↓reduceIte, List.mem_cons] at hw1
      simp only [ite_eq_right (Ne.symm hne)] at hw2
      rcases hw1 with rfl | hw1'
      · exact hv_not d₂ hd₂ hw2
      · exact hinv.bkt_disj d₁ hd₁ d₂ hd₂ hne w hw1' hw2
    · simp only [ite_eq_right h1] at hw1
      by_cases h2 : d₂ = c1
      · subst h2; simp only [↓reduceIte, List.mem_cons] at hw2
        rcases hw2 with rfl | hw2'
        · exact hv_not d₁ hd₁ hw1
        · exact hinv.bkt_disj d₁ hd₁ d₂ hd₂ hne w hw1 hw2'
      · simp only [ite_eq_right h2] at hw2
        exact hinv.bkt_disj d₁ hd₁ d₂ hd₂ hne w hw1 hw2
  · intro d hd; by_cases hdc : d = c1
    · subst hdc; simp only [↓reduceIte]
      rw [list_getD_set_eq (by rw [hinv.head_len]; exact hd)]; rfl
    · simp only [ite_eq_right hdc]
      rw [list_getD_set_ne (Ne.symm hdc), hinv.head_eq d hd]
  · intro d hd i hi
    by_cases hdc : d = c1
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceDIte]
        by_cases hold : head.getD d 0 < n
        · rw [ite_eq_left hold]
          have hne_v : head.getD d 0 ≠ v := by
            rw [hold_eq]
            cases hL : bkt d with
            | nil => rw [hold_eq, hL] at hold; simp at hold
            | cons a l =>
              simp only [List.headD_cons]
              intro heq; exact hv_not d hd (hL ▸ heq ▸ List.mem_cons_self)
          rw [list_getD_set_ne hne_v, list_getD_set_eq (by rw [hinv.prev_len]; exact hv_lt)]
        · rw [ite_eq_right hold, list_getD_set_eq (by rw [hinv.prev_len]; exact hv_lt)]
      | succ j =>
        simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        have hj : j < (bkt d).length := by simp only [List.length_cons] at hi; wr_omega
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          have hold_val : head.getD d 0 = (bkt d)[0]'hj := by
            rw [hold_eq]
            generalize hL : bkt d = L at hj ⊢
            cases L with
            | nil => simp at hj
            | cons a l => rfl
          have hold_lt : head.getD d 0 < n := by
            rw [hold_val]; exact hinv.bkt_lt d hd _ (List.getElem_mem hj)
          rw [ite_eq_left hold_lt, hold_val,
            list_getD_set_eq (by simp [hinv.prev_len]; exact hinv.bkt_lt d hd _ (List.getElem_mem hj))]
        | succ j' =>
          simp only [List.getElem_cons_succ]
          have hne_v : v ≠ (bkt d)[j' + 1]'hj := fun heq =>
            hv_not d hd (heq ▸ List.getElem_mem hj)
          have hne_old : head.getD d 0 ≠ (bkt d)[j' + 1]'hj := by
            rw [hold_eq]
            have h0_lt : 0 < (bkt d).length := by wr_omega
            have hhead_eq0 : (bkt d).headD n = (bkt d)[0]'h0_lt := by
              generalize hL : bkt d = L at h0_lt ⊢
              cases L with
              | nil => simp at h0_lt
              | cons a l => rfl
            rw [hhead_eq0]
            have hnd := List.nodup_iff_injective_getElem.mp (hinv.bkt_nodup d hd)
            intro heq
            have h := congrArg Fin.val (hnd (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨j' + 1, hj⟩) heq)
            dsimp only at h; wr_omega
          have hprev' : (if head.getD d 0 < n then (prev.set v n).set (head.getD d 0) v else prev.set v n).getD
              ((bkt d)[j' + 1]'hj) 0 = prev.getD ((bkt d)[j' + 1]'hj) 0 := by
            split_ifs
            · rw [list_getD_set_ne hne_old, list_getD_set_ne hne_v]
            · rw [list_getD_set_ne hne_v]
          rw [hprev', hinv.prev_eq d hd (j' + 1) hj]
          simp
    · simp only [ite_eq_right hdc] at hi ⊢
      have hne_v : v ≠ (bkt d)[i]'hi := fun heq => hv_not d hd (heq ▸ List.getElem_mem hi)
      by_cases hold : head.getD c1 0 < n
      · rw [ite_eq_left hold]
        have hold_mem : head.getD c1 0 ∈ bkt c1 := by
          rw [hold_eq]
          cases hL : bkt c1 with
          | nil => rw [hold_eq, hL] at hold; simp at hold
          | cons a l => exact List.mem_cons_self
        have hne_old : head.getD c1 0 ≠ (bkt d)[i]'hi := fun heq =>
          hinv.bkt_disj c1 hc1 d hd (Ne.symm hdc) _ hold_mem (heq ▸ List.getElem_mem hi)
        rw [list_getD_set_ne hne_old, list_getD_set_ne hne_v]
        exact hinv.prev_eq d hd i hi
      · rw [ite_eq_right hold, list_getD_set_ne hne_v]
        exact hinv.prev_eq d hd i hi
  · intro d hd i hi
    by_cases hdc : d = c1
    · subst hdc; simp only [↓reduceIte] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [list_getD_set_eq (by rw [hinv.next_len]; exact hv_lt), hold_eq]
        cases hL : bkt d with
        | nil => simp
        | cons a l => simp
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < (bkt d).length := by simp only [List.length_cons] at hi; wr_omega
        have hne_v : v ≠ (bkt d)[j]'hj := fun heq => hv_not d hd (heq ▸ List.getElem_mem hj)
        rw [list_getD_set_ne hne_v, hinv.next_eq d hd j hj]
        by_cases hj1 : j + 1 < (bkt d).length
        · have hi1 : j + 1 + 1 < (v :: bkt d).length := by simp only [List.length_cons]; wr_omega
          simp only [hj1, hi1, ↓reduceDIte]
        · have hi1 : ¬ j + 1 + 1 < (v :: bkt d).length := by simp only [List.length_cons]; wr_omega
          simp only [hj1, hi1, ↓reduceDIte]
    · simp only [ite_eq_right hdc] at hi ⊢
      have hne_v : v ≠ (bkt d)[i]'hi := fun heq => hv_not d hd (heq ▸ List.getElem_mem hi)
      rw [list_getD_set_ne hne_v]
      exact hinv.next_eq d hd i hi

/-! ## Word-RAM procedures: `niInit` and `niMoveBucket` -/

/-- Initialize the doubly-linked bucket queue arrays `head`, `prev`, `next` for `n ≥ 1` vertices
all placed in bucket `0`. -/
wram_def niInit (head, prev, next, n) {
  for i in 0 .. n {
    if i == 0 {
      mem[head + i] := 0
      mem[prev + i] := n
    } else {
      mem[head + i] := n
      mem[prev + i] := i - 1
    }
    if i + 1 < n {
      mem[next + i] := i + 1
    } else {
      mem[next + i] := n
    }
  }
  return 0
}

/-- Specification of `niInit`: initializes `head`, `prev`, `next` (from `n` zeros each) so that
`BucketInv n head prev next (niInitBkt n)` holds. -/
def niInitSpec (w : ℕ) : Spec ℕ where
  pre := fun n args => ⨆ (head : ℕ) (prev : ℕ) (next : ℕ),
    ⌜args = [head, prev, next, n] ∧ 0 < n ∧ n < 2 ^ w⌝ *
    Assn.list head (List.replicate n 0) *
    Assn.list prev (List.replicate n 0) *
    Assn.list next (List.replicate n 0)
  post := fun n args r => ⨆ (head : ℕ) (prev : ℕ) (next : ℕ),
    ⌜args = [head, prev, next, n] ∧ r = 0⌝ *
    Assn.list head (niInitHead n n) *
    Assn.list prev (niInitPrev n n) *
    Assn.list next (niInitNext n n)

theorem niInit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some niInit) :
    Meets w p f ((niInitSpec w).withCost fun n _ => 55 * n + 20) := by
  sep_enter n with hn hnw
  sep_apply (congrArg (Assn.list head) (niInitHead_zero n)).symm
  sep_apply (congrArg (Assn.list prev) (niInitPrev_zero n)).symm
  sep_apply (congrArg (Assn.list next) (niInitNext_zero n)).symm
  sep_for fun i =>
    ⟨[head, prev, next, n, i],
      i ≤ n,
      40 * (n - i) + 5,
      [Assn.list head (niInitHead n i),
       Assn.list prev (niInitPrev n i),
       Assn.list next (niInitNext n i)]⟩
  · have hlH := length_niInitHead n i
    have hlP := length_niInitPrev n i
    have hlN := length_niInitNext n i
    sep_step -- if i == 0
    · subst hcond
      sep_step -- seq_assoc
      sep_step -- mem[head + i] := 0
      sep_step -- mem[prev + i] := n
      have hH : (niInitHead n 0).set 0 0 = niInitHead n 1 := by
        simpa using niInitHead_set (n := n) (i := 0) hn
      have hP : (niInitPrev n 0).set 0 n = niInitPrev n 1 := by
        simpa using niInitPrev_set (n := n) (i := 0) hn
      rw [hH, hP]
      sep_step -- if i + 1 < n
      · sep_run
        · simpa [hcond] using niInitNext_set (n := n) (i := 0) hn
      · sep_run
        · simpa [Nat.not_lt.mpr hcond] using niInitNext_set (n := n) (i := 0) hn
    · sep_step -- seq_assoc
      sep_step -- mem[head + i] := n
      sep_step -- mem[prev + i] := i - 1
      have hH : (niInitHead n i).set i n = niInitHead n (i + 1) := by
        simpa [hcond] using niInitHead_set (n := n) (i := i) hhi
      have hP : (niInitPrev n i).set i (i - 1) = niInitPrev n (i + 1) := by
        simpa [hcond] using niInitPrev_set (n := n) (i := i) hhi
      rw [hH, hP]
      sep_step -- if i + 1 < n
      · sep_run
        · simpa [hcond_1] using niInitNext_set (n := n) (i := i) hhi
      · sep_run
        · simpa [Nat.not_lt.mpr hcond_1] using niInitNext_set (n := n) (i := i) hhi
  · sep_run

/-- Move vertex `v` from bucket `c` to the front of bucket `c + 1` in `O(1)` time. -/
wram_def niMoveBucket (head, prev, next, n, v, c) {
  pv := mem[prev + v]
  nv := mem[next + v]
  if pv < n {
    mem[next + pv] := nv
  } else {
    mem[head + c] := nv
  }
  if nv < n {
    mem[prev + nv] := pv
  }
  c1 := c + 1
  old := mem[head + c1]
  mem[prev + v] := n
  mem[next + v] := old
  if old < n {
    mem[prev + old] := v
  }
  mem[head + c1] := v
  return 0
}

/-- Pure bucket move: unlink `v` from bucket `c` and push `v` onto the front of bucket `c + 1`. -/
def moveBucketState (n v c : ℕ) (head prev next : List ℕ) (bkt : ℕ → List ℕ) :
    List ℕ × List ℕ × List ℕ × (ℕ → List ℕ) :=
  let pv := prev.getD v 0
  let nv := next.getD v 0
  let head1 := if pv < n then head else head.set c nv
  let next1 := if pv < n then next.set pv nv else next
  let prev1 := if nv < n then prev.set nv pv else prev
  let bkt1 := fun d => if d = c then (bkt c).erase v else bkt d
  let c1 := c + 1
  let old := head1.getD c1 0
  let prev2 := prev1.set v n
  let next2 := next1.set v old
  let prev3 := if old < n then prev2.set old v else prev2
  let head2 := head1.set c1 v
  let bkt2 := fun d => if d = c1 then v :: bkt1 c1 else bkt1 d
  (head2, prev3, next2, bkt2)

private theorem moveBucketState_spec {n v c : ℕ} {head prev next : List ℕ} {bkt : ℕ → List ℕ}
    (hinv : BucketInv n head prev next bkt) (hc1 : c + 1 < n) (hv : v ∈ bkt c) :
    let res := moveBucketState n v c head prev next bkt
    BucketInv n res.1 res.2.1 res.2.2.1 res.2.2.2 ∧
    (∀ d < n, ∀ w < n, w ∈ res.2.2.2 d ↔
      (w = v ∧ d = c + 1) ∨ (w ≠ v ∧ w ∈ bkt d)) := by
  have hc : c < n := by wr_omega
  have hv_lt : v < n := hinv.bkt_lt c hc v hv
  obtain ⟨hnot, hmem_c, hinv1⟩ := bucketInv_erase hinv hc hv
  simp only [↓reduceIte] at hmem_c
  have hinv2 := bucketInv_push hinv1 hc1 hv_lt hnot
  refine ⟨hinv2, fun d hd w hw => ?_⟩
  simp only [moveBucketState]
  by_cases hd1 : d = c + 1
  · subst hd1
    have hne : c + 1 ≠ c := by wr_omega
    simp only [↓reduceIte, ite_eq_right hne, List.mem_cons]
    constructor
    · rintro (rfl | hw1)
      · exact Or.inl ⟨rfl, trivial⟩
      · exact Or.inr ⟨fun h => hnot (c + 1) hc1 (by simp only [ite_eq_right hne]; exact h ▸ hw1), hw1⟩
    · rintro (⟨rfl, _⟩ | ⟨hne_v, hw1⟩)
      · exact Or.inl rfl
      · exact Or.inr hw1
  · simp only [ite_eq_right hd1]
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte, hmem_c]
      constructor
      · intro h; exact Or.inr ⟨h.2, h.1⟩
      · rintro (⟨_, hbad⟩ | ⟨h1, h2⟩)
        · exact (hd1 hbad).elim
        · exact ⟨h2, h1⟩
    · simp only [ite_eq_right hdc]
      constructor
      · intro h; exact Or.inr ⟨fun heq => hinv.bkt_disj c hc d hd (Ne.symm hdc) v hv (heq ▸ h), h⟩
      · rintro (⟨_, hbad⟩ | ⟨_, h2⟩)
        · exact (hd1 hbad).elim
        · exact h2

/-- Argument bundle for `niMoveBucket`. -/
structure MoveBktArg where
  n : ℕ
  v : ℕ
  c : ℕ
  head : List ℕ
  prev : List ℕ
  next : List ℕ
  bkt : ℕ → List ℕ

/-- Specification of `niMoveBucket`. -/
def niMoveBucketSpec (w : ℕ) : Spec MoveBktArg where
  pre := fun x args => ⨆ (headP : ℕ) (prevP : ℕ) (nextP : ℕ),
    ⌜args = [headP, prevP, nextP, x.n, x.v, x.c] ∧
      BucketInv x.n x.head x.prev x.next x.bkt ∧
      x.c + 1 < x.n ∧ x.v ∈ x.bkt x.c ∧ x.n < 2 ^ w⌝ *
    Assn.list headP x.head * Assn.list prevP x.prev * Assn.list nextP x.next
  post := fun x args r => ⨆ (headP : ℕ) (prevP : ℕ) (nextP : ℕ),
    let res := moveBucketState x.n x.v x.c x.head x.prev x.next x.bkt
    ⌜args = [headP, prevP, nextP, x.n, x.v, x.c] ∧ r = 0⌝ *
    Assn.list headP res.1 * Assn.list prevP res.2.1 * Assn.list nextP res.2.2.1

theorem niMoveBucket_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some niMoveBucket) :
    Meets w p f ((niMoveBucketSpec w).withCost fun _ _ => 75) := by
  sep_enter x with hinv hc1 hv_mem hnw
  have hc : x.c < x.n := by wr_omega
  have hv_lt : x.v < x.n := hinv.bkt_lt x.c hc x.v hv_mem
  have hlH := hinv.head_len
  have hlP := hinv.prev_len
  have hlN := hinv.next_len
  obtain ⟨_, _, hinv1⟩ := bucketInv_erase hinv hc hv_mem
  have hpv_get : x.prev[x.v]'(by wr_omega) = x.prev.getD x.v 0 := (List.getD_eq_getElem _ _ _).symm
  have hnv_get : x.next[x.v]'(by wr_omega) = x.next.getD x.v 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step -- pv := mem[prev + v]
  rw [hpv_get] at hpv; subst hpv
  sep_step -- nv := mem[next + v]
  rw [hnv_get] at hnv; subst hnv
  -- Unify after `if pv < n` and `if nv < n` directly via `moveBucketState`:
  have hpv_le : x.prev.getD x.v 0 ≤ x.n := by
    obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv_mem
    rw [← hvk, hinv.prev_eq x.c hc k hk]
    split_ifs
    · exact le_rfl
    · exact Nat.le_of_lt (hinv.bkt_lt x.c hc _ (List.getElem_mem _))
  have hnv_le : x.next.getD x.v 0 ≤ x.n := by
    obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv_mem
    rw [← hvk, hinv.next_eq x.c hc k hk]
    split_ifs
    · exact Nat.le_of_lt (hinv.bkt_lt x.c hc _ (List.getElem_mem _))
    · exact le_rfl
  wr_set pv0 := x.prev.getD x.v 0
  wr_set nv0 := x.next.getD x.v 0
  let head1 := if pv0 < x.n then x.head else x.head.set x.c nv0
  let next1 := if pv0 < x.n then x.next.set pv0 nv0 else x.next
  let prev1 := if nv0 < x.n then x.prev.set nv0 pv0 else x.prev
  have hhead1_len : head1.length = x.n := hinv1.head_len
  have hnext1_len : next1.length = x.n := hinv1.next_len
  have hprev1_len : prev1.length = x.n := hinv1.prev_len
  have hold_le : head1.getD (x.c + 1) 0 ≤ x.n := by
    rw [hinv1.head_eq (x.c + 1) hc1]
    cases hL : (if x.c + 1 = x.c then (x.bkt x.c).erase x.v else x.bkt (x.c + 1)) with
    | nil => simp
    | cons a l =>
      simp only [List.headD_cons]
      exact Nat.le_of_lt (hinv1.bkt_lt (x.c + 1) hc1 a (by rw [hL]; exact List.mem_cons_self))
  sep_step -- if pv < n
  · sep_step -- mem[next + pv] := nv
    have hH1 : x.head = head1 := (ite_eq_left hcond).symm
    have hN1 : x.next.set pv0 nv0 = next1 := (ite_eq_left hcond).symm
    rw [hH1, hN1]
    sep_step -- if nv < n
    · sep_step -- mem[prev + nv] := pv
      have hP1 : x.prev.set nv0 pv0 = prev1 := (ite_eq_left hcond_1).symm
      rw [hP1]
      sep_step -- c1 := c + 1
      subst hc1_1
      sep_step -- old := mem[head + c1]
      have hold_get : head1[x.c + 1]'(by wr_omega) = head1.getD (x.c + 1) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hold_get] at hold; subst hold
      sep_step -- mem[prev + v] := n
      sep_step -- mem[next + v] := old
      sep_step -- if old < n
      · sep_step -- mem[prev + old] := v
        sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, head1, prev1,
            ite_eq_left hcond, ite_eq_left hcond_1, ite_eq_left hcond_2]
      · sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, prev1,
            ite_eq_left hcond, ite_eq_left hcond_1, ite_eq_right (Nat.not_lt.mpr hcond_2)]
    · have hP1 : x.prev = prev1 := (ite_eq_right (Nat.not_lt.mpr hcond_1)).symm
      rw [hP1]
      sep_step -- skip
      sep_step -- c1 := c + 1
      subst hc1_1
      sep_step -- old := mem[head + c1]
      have hold_get : head1[x.c + 1]'(by wr_omega) = head1.getD (x.c + 1) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hold_get] at hold; subst hold
      sep_step -- mem[prev + v] := n
      sep_step -- mem[next + v] := old
      sep_step -- if old < n
      · sep_step -- mem[prev + old] := v
        sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, head1, prev1,
            ite_eq_left hcond, ite_eq_right (Nat.not_lt.mpr hcond_1), ite_eq_left hcond_2]
      · sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, prev1,
            ite_eq_left hcond, ite_eq_right (Nat.not_lt.mpr hcond_1), ite_eq_right (Nat.not_lt.mpr hcond_2)]
  · sep_step -- mem[head + c] := nv
    have hH1 : x.head.set x.c nv0 = head1 := (ite_eq_right (Nat.not_lt.mpr hcond)).symm
    have hN1 : x.next = next1 := (ite_eq_right (Nat.not_lt.mpr hcond)).symm
    rw [hH1, hN1]
    sep_step -- if nv < n
    · sep_step -- mem[prev + nv] := pv
      have hP1 : x.prev.set nv0 pv0 = prev1 := (ite_eq_left hcond_1).symm
      rw [hP1]
      sep_step -- c1 := c + 1
      subst hc1_1
      sep_step -- old := mem[head + c1]
      have hold_get : head1[x.c + 1]'(by wr_omega) = head1.getD (x.c + 1) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hold_get] at hold; subst hold
      sep_step -- mem[prev + v] := n
      sep_step -- mem[next + v] := old
      sep_step -- if old < n
      · sep_step -- mem[prev + old] := v
        sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, head1, prev1,
            ite_eq_right (Nat.not_lt.mpr hcond), ite_eq_left hcond_1, ite_eq_left hcond_2]
      · sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, prev1,
            ite_eq_right (Nat.not_lt.mpr hcond), ite_eq_left hcond_1, ite_eq_right (Nat.not_lt.mpr hcond_2)]
    · have hP1 : x.prev = prev1 := (ite_eq_right (Nat.not_lt.mpr hcond_1)).symm
      rw [hP1]
      sep_step -- skip
      sep_step -- c1 := c + 1
      subst hc1_1
      sep_step -- old := mem[head + c1]
      have hold_get : head1[x.c + 1]'(by wr_omega) = head1.getD (x.c + 1) 0 := (List.getD_eq_getElem _ _ _).symm
      rw [hold_get] at hold; subst hold
      sep_step -- mem[prev + v] := n
      sep_step -- mem[next + v] := old
      sep_step -- if old < n
      · sep_step -- mem[prev + old] := v
        sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, head1, prev1,
            ite_eq_right (Nat.not_lt.mpr hcond), ite_eq_right (Nat.not_lt.mpr hcond_1), ite_eq_left hcond_2]
      · sep_step -- mem[head + c1] := v
        sep_run
        · rw [← hH1] at hcond_2
          simp only [moveBucketState, pv0, nv0, prev1,
            ite_eq_right (Nat.not_lt.mpr hcond), ite_eq_right (Nat.not_lt.mpr hcond_1),
            ite_eq_right (Nat.not_lt.mpr hcond_2)]

/-! ## MAO invariants, pure scan step, and `niScan` -/

/-- State bundle manipulated by `niScan` and `niMain`. -/
structure MaoState where
  head : List ℕ
  prev : List ℕ
  next : List ℕ
  key : List ℕ
  vis : List ℕ
  bkt : ℕ → List ℕ
  es : List (ℕ × ℕ)
  maxK : ℕ

/-- Pure step for processing one neighbour `v` of popped vertex `u` in `niScan`. -/
def niScanStep (n k u : ℕ) (st : MaoState) (v : ℕ) : MaoState :=
  if st.vis.getD v 0 = 0 then
    let c := st.key.getD v 0
    let es' := if c < k then st.es ++ [(u, v)] else st.es
    let c1 := c + 1
    let key' := st.key.set v c1
    let mb := moveBucketState n v c st.head st.prev st.next st.bkt
    let mk' := if st.maxK < c1 then c1 else st.maxK
    { head := mb.1, prev := mb.2.1, next := mb.2.2.1, key := key', vis := st.vis,
      bkt := mb.2.2.2, es := es', maxK := mk' }
  else st

/-- Fold `niScanStep` over a prefix of `u`'s neighbour list. -/
def niScanList (n k u : ℕ) (st : MaoState) (nbrs : List ℕ) : MaoState :=
  nbrs.foldl (niScanStep n k u) st

private theorem niScanList_take_succ (n k u : ℕ) (st : MaoState) {nbrs : List ℕ} {r : ℕ}
    (hr : r < nbrs.length) :
    niScanList n k u st (nbrs.take (r + 1)) =
      niScanStep n k u (niScanList n k u st (nbrs.take r)) (nbrs.getD r 0) := by
  simp only [niScanList, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hr]

/-- Computable adjacency test matching `G.adj.Adj u v`. -/
def adjBool (G : Graph) (u v : ℕ) : Bool :=
  u != v && G.edges.any fun e => (e.1 == u && e.2 == v) || (e.2 == u && e.1 == v)

private lemma adjBool_eq_true_iff (G : Graph) (u v : ℕ) :
    adjBool G u v = true ↔ G.adj.Adj u v := by
  simp only [adjBool, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, Graph.adj, Joins, and_comm]

/-- Outer MAO invariant before popping vertex `popped.length` (`0 ≤ popped.length ≤ G.n`). -/
structure MaoOuterInv (G : Graph) (k : ℕ) (popped : List ℕ) (st : MaoState) : Prop where
  len_le : popped.length ≤ G.n
  nodup : popped.Nodup
  popped_lt : ∀ u ∈ popped, u < G.n
  key_len : st.key.length = G.n
  vis_len : st.vis.length = G.n
  mk_lt : st.maxK < G.n
  bkt_inv : BucketInv G.n st.head st.prev st.next st.bkt
  vis_iff : ∀ v < G.n, st.vis.getD v 0 = if v ∈ popped then 1 else 0
  key_eq : ∀ v < G.n, v ∉ popped →
    st.key.getD v 0 = (popped.filter fun w => adjBool G w v).length
  bkt_iff : ∀ c < G.n, ∀ v < G.n, v ∈ st.bkt c ↔ v ∉ popped ∧ st.key.getD v 0 = c
  mk_ge : ∀ v < G.n, v ∉ popped → st.key.getD v 0 ≤ st.maxK
  mao_prefix : ∀ (i : ℕ) (hi : i < popped.length) (v : ℕ), v < G.n → v ∉ popped.take i →
    ((popped.take i).filter fun w => adjBool G w v).length ≤
      ((popped.take i).filter fun w => adjBool G w (popped[i]'hi)).length
  edges_valid : ∀ e ∈ st.es, e.1 < G.n ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2
  edges_nodup : (st.es.map fun e => s(e.1, e.2)).Nodup
  edges_sound : ∀ e ∈ st.es, ∃ (i : ℕ) (hi : i < popped.length),
    e.1 = popped[i]'hi ∧ e.2 ∉ popped.take (i + 1) ∧
    ((popped.take i).filter fun w => adjBool G w e.2).length < k
  edges_complete : ∀ (i : ℕ) (hi : i < popped.length) (v : ℕ),
    v < G.n → v ∉ popped.take (i + 1) → G.adj.Adj (popped[i]'hi) v →
    ((popped.take i).filter fun w => adjBool G w v).length < k →
    (popped[i]'hi, v) ∈ st.es

/-- Inner MAO invariant during the neighbour scan of popped vertex `u` after processing
`done = (incNbrList G u).take r`. -/
structure MaoScanInv (G : Graph) (k u : ℕ) (popped : List ℕ) (done : List ℕ) (st : MaoState) : Prop where
  u_lt : u < G.n
  u_not_mem : u ∉ popped
  nodup : popped.Nodup
  popped_lt : ∀ w ∈ popped, w < G.n
  key_len : st.key.length = G.n
  vis_len : st.vis.length = G.n
  mk_lt : st.maxK < G.n
  bkt_inv : BucketInv G.n st.head st.prev st.next st.bkt
  vis_iff : ∀ v < G.n, st.vis.getD v 0 = if v ∈ popped ++ [u] then 1 else 0
  key_eq : ∀ v < G.n, v ∉ popped ++ [u] →
    st.key.getD v 0 = (popped.filter fun w => adjBool G w v).length + (if v ∈ done then 1 else 0)
  bkt_iff : ∀ c < G.n, ∀ v < G.n, v ∈ st.bkt c ↔ v ∉ popped ++ [u] ∧ st.key.getD v 0 = c
  mk_ge : ∀ v < G.n, v ∉ popped ++ [u] → st.key.getD v 0 ≤ st.maxK
  edges_valid : ∀ e ∈ st.es, e.1 < G.n ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2
  edges_nodup : (st.es.map fun e => s(e.1, e.2)).Nodup
  edges_sound : ∀ e ∈ st.es,
    (∃ (i : ℕ) (hi : i < popped.length),
      e.1 = popped[i]'hi ∧ e.2 ∉ popped.take (i + 1) ∧
      ((popped.take i).filter fun w => adjBool G w e.2).length < k) ∨
    (e.1 = u ∧ e.2 ∈ done ∧ e.2 ∉ popped ++ [u] ∧
      (popped.filter fun w => adjBool G w e.2).length < k)
  edges_old_complete : ∀ (i : ℕ) (hi : i < popped.length) (v : ℕ),
    v < G.n → v ∉ popped.take (i + 1) → G.adj.Adj (popped[i]'hi) v →
    ((popped.take i).filter fun w => adjBool G w v).length < k →
    (popped[i]'hi, v) ∈ st.es
  edges_new_complete : ∀ v ∈ done, v ∉ popped ++ [u] →
    (popped.filter fun w => adjBool G w v).length < k → (u, v) ∈ st.es

private theorem mao_es_length_le_m {G : Graph} {es : List (ℕ × ℕ)}
    (hval : ∀ e ∈ es, e.1 < G.n ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2)
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup) :
    es.length ≤ G.m := by
  classical
  let S := (G.edges.map fun e => s(e.1, e.2)).toFinset
  have hS_le : S.card ≤ G.m := (List.toFinset_card_le _).trans (by simp [Graph.m])
  have hsub : (es.map fun e => s(e.1, e.2)).toFinset ⊆ S := by
    intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨e, he, rfl⟩ := hs
    obtain ⟨_, e', he', hje⟩ := (hval e he).2.2
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨e', he', ?_⟩
    rcases hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Sym2.eq_swap
  have hlen : es.length = (es.map fun e => s(e.1, e.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  exact hlen ▸ (Finset.card_le_card hsub).trans hS_le

private theorem mao_es_length_lt_m_of_new {G : Graph} (hG : G.IsValid) {es : List (ℕ × ℕ)} {u v : ℕ}
    (hval : ∀ e ∈ es, e.1 < G.n ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2)
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup)
    (hadj : G.adj.Adj u v) (hnot : s(u, v) ∉ es.map fun e => s(e.1, e.2)) :
    es.length < G.m := by
  have hlt := hG.adj_lt hadj
  have hval' : ∀ e ∈ es ++ [(u, v)], e.1 < G.n ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2 := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hval e h1
    · rw [List.mem_singleton] at h2; subst h2; exact ⟨hlt.1, hlt.2, hadj⟩
  have hnd' : ((es ++ [(u, v)]).map fun e => s(e.1, e.2)).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot hx
  have hle := mao_es_length_le_m hval' hnd'
  simp only [List.length_append, List.length_singleton] at hle
  wr_omega

private theorem niScanStep_inv {G : Graph} (hG : G.IsSimple) {k u v : ℕ}
    {popped done : List ℕ} {st : MaoState}
    (hinv : MaoScanInv G k u popped done st)
    (hadj : G.adj.Adj u v) (hv_not_done : v ∉ done) :
    let st' := niScanStep G.n k u st v
    MaoScanInv G k u popped (done ++ [v]) st' ∧ st'.maxK ≤ st.maxK + 1 := by
  have hv_lt : v < G.n := (hG.1.adj_lt hadj).2
  by_cases hvis : st.vis.getD v 0 = 0
  · -- `v` is unvisited: `v ∉ popped ++ [u]`.
    have hv_not_pop : v ∉ popped ++ [u] := by
      intro hm
      have h1 := hinv.vis_iff v hv_lt
      rw [ite_eq_left hm] at h1
      wr_omega
    have hv_not_p : v ∉ popped := fun h => hv_not_pop (List.mem_append_left _ h)
    have hv_ne_u : v ≠ u := fun h => hv_not_pop (List.mem_append_right _ (List.mem_singleton.mpr h))
    wr_set c := st.key.getD v 0
    have hc_eq : c = (popped.filter fun w => adjBool G w v).length := by
      have h := hinv.key_eq v hv_lt hv_not_pop
      rwa [ite_eq_right hv_not_done, Nat.add_zero] at h
    -- Show `c + 1 < G.n`: `u` and `v` are two distinct vertices in `range G.n \ popped.toFinset`.
    have hc1_lt : c + 1 < G.n := by
      classical
      have h1 : c ≤ popped.length := by rw [hc_eq]; exact List.length_filter_le _ _
      have hsub : popped.toFinset ⊆ ((Finset.range G.n).erase u).erase v := by
        intro w hw
        have hw' := List.mem_toFinset.mp hw
        refine Finset.mem_erase.mpr ⟨fun h => hv_not_p (h ▸ hw'),
          Finset.mem_erase.mpr ⟨fun h => hinv.u_not_mem (h ▸ hw'),
            Finset.mem_range.mpr (hinv.popped_lt w hw')⟩⟩
      have hcard_p : popped.length = popped.toFinset.card := (List.toFinset_card_of_nodup hinv.nodup).symm
      have hu_in : u ∈ Finset.range G.n := Finset.mem_range.mpr hinv.u_lt
      have hv_in : v ∈ (Finset.range G.n).erase u :=
        Finset.mem_erase.mpr ⟨hv_ne_u, Finset.mem_range.mpr hv_lt⟩
      have hcard1 := Finset.card_erase_add_one hu_in
      have hcard2 := Finset.card_erase_add_one hv_in
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard1
      wr_omega
    have hv_bkt : v ∈ st.bkt c := (hinv.bkt_iff c (by wr_omega) v hv_lt).mpr ⟨hv_not_pop, rfl⟩
    obtain ⟨hbkt', hbkt'_iff⟩ := moveBucketState_spec hinv.bkt_inv hc1_lt hv_bkt
    have hnot_sym2 : s(u, v) ∉ st.es.map fun e => s(e.1, e.2) := by
      rw [List.mem_map]
      rintro ⟨e, he, hsym⟩
      rcases hinv.edges_sound e he with ⟨i, hi, he1, he2_not, _⟩ | ⟨he1, he2_done, _, _⟩
      · have he1_pop : e.1 ∈ popped := he1 ▸ List.getElem_mem hi
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hinv.u_not_mem (h1 ▸ he1_pop)
        · exact hv_not_p (h1 ▸ he1_pop)
      · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hv_not_done (h2 ▸ he2_done)
        · exact hv_ne_u (by wr_omega)
    have hmk_le : (if st.maxK < c + 1 then c + 1 else st.maxK) ≤ st.maxK + 1 := by
      have hle := hinv.mk_ge v hv_lt hv_not_pop
      split_ifs <;> wr_omega
    refine ⟨?_, by simp only [niScanStep, ite_eq_left hvis]; exact hmk_le⟩
    simp only [niScanStep, ite_eq_left hvis]
    refine ⟨hinv.u_lt, hinv.u_not_mem, hinv.nodup, hinv.popped_lt,
      by dsimp only; simp [hinv.key_len], hinv.vis_len,
      by dsimp only; split_ifs; exact hc1_lt; exact hinv.mk_lt,
      hbkt', hinv.vis_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `key_eq`
      intro w hw hw_not
      dsimp only
      by_cases hwv : w = v
      · subst hwv
        rw [list_getD_set_eq (by rw [hinv.key_len]; exact hw), ite_eq_left (by simp)]
        exact congrArg (· + 1) hc_eq
      · rw [list_getD_set_ne (Ne.symm hwv), hinv.key_eq w hw hw_not]
        have hmem_iff : w ∈ done ++ [v] ↔ w ∈ done := by simp [hwv]
        by_cases hd : w ∈ done
        · rw [ite_eq_left (hmem_iff.mpr hd), ite_eq_left hd]
        · rw [ite_eq_right (mt hmem_iff.mp hd), ite_eq_right hd]
    · -- `bkt_iff`
      intro d hd w hw
      dsimp only
      rw [hbkt'_iff d hd w hw]
      by_cases hwv : w = v
      · subst hwv
        rw [list_getD_set_eq (by rw [hinv.key_len]; exact hw)]
        simp only [hv_not_pop, not_false_eq_true, true_and, ne_eq, not_true_eq_false, false_and,
          or_false, c, eq_comm]
      · rw [list_getD_set_ne (Ne.symm hwv), hinv.bkt_iff d hd w hw]
        simp [hwv]
    · -- `mk_ge`
      intro w hw hw_not
      dsimp only
      by_cases hwv : w = v
      · subst hwv
        rw [list_getD_set_eq (by rw [hinv.key_len]; exact hw)]
        split_ifs <;> wr_omega
      · rw [list_getD_set_ne (Ne.symm hwv)]
        have := hinv.mk_ge w hw hw_not
        split_ifs <;> wr_omega
    · -- `edges_valid`
      intro e he
      dsimp only at he
      split_ifs at he with hck
      · rcases List.mem_append.mp he with h1 | h2
        · exact hinv.edges_valid e h1
        · rw [List.mem_singleton] at h2; subst h2; exact ⟨hinv.u_lt, hv_lt, hadj⟩
      · exact hinv.edges_valid e he
    · -- `edges_nodup`
      dsimp only
      split_ifs with hck
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hinv.edges_nodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq; exact hnot_sym2 hx
      · exact hinv.edges_nodup
    · -- `edges_sound`
      intro e he
      dsimp only at he
      split_ifs at he with hck
      · rcases List.mem_append.mp he with h1 | h2
        · rcases hinv.edges_sound e h1 with h1' | ⟨hu', hd', hnp', hk'⟩
          · exact Or.inl h1'
          · exact Or.inr ⟨hu', List.mem_append_left _ hd', hnp', hk'⟩
        · rw [List.mem_singleton] at h2; subst h2
          exact Or.inr ⟨rfl, List.mem_append_right _ List.mem_cons_self, hv_not_pop, hc_eq ▸ hck⟩
      · rcases hinv.edges_sound e he with h1' | ⟨hu', hd', hnp', hk'⟩
        · exact Or.inl h1'
        · exact Or.inr ⟨hu', List.mem_append_left _ hd', hnp', hk'⟩
    · -- `edges_old_complete`
      intro i hi w hw hw_not hadj_w hlt_k
      dsimp only
      have hm := hinv.edges_old_complete i hi w hw hw_not hadj_w hlt_k
      split_ifs
      · exact List.mem_append_left _ hm
      · exact hm
    · -- `edges_new_complete`
      intro w hw_done hw_not hlt_k
      dsimp only
      rcases List.mem_append.mp hw_done with h1 | h2
      · have hm := hinv.edges_new_complete w h1 hw_not hlt_k
        split_ifs
        · exact List.mem_append_left _ hm
        · exact hm
      · rw [List.mem_singleton] at h2; subst h2
        have hck : c < k := hc_eq.symm ▸ hlt_k
        rw [ite_eq_left hck]; exact List.mem_append_right _ List.mem_cons_self
  · -- `v` is already visited: `v ∈ popped ++ [u]`, state unchanged.
    have hv_in : v ∈ popped ++ [u] := by
      by_contra hnot
      have h1 := hinv.vis_iff v hv_lt
      rw [ite_eq_right hnot] at h1
      exact hvis h1
    simp only [niScanStep, ite_eq_right hvis]
    refine ⟨⟨hinv.u_lt, hinv.u_not_mem, hinv.nodup, hinv.popped_lt, hinv.key_len, hinv.vis_len,
      hinv.mk_lt, hinv.bkt_inv, hinv.vis_iff, ?_, hinv.bkt_iff, hinv.mk_ge, hinv.edges_valid,
      hinv.edges_nodup, ?_, hinv.edges_old_complete, ?_⟩, Nat.le_succ _⟩
    · intro w hw hw_not
      have hwv : w ≠ v := fun h => hw_not (h ▸ hv_in)
      rw [hinv.key_eq w hw hw_not]
      have hmem_iff : w ∈ done ++ [v] ↔ w ∈ done := by simp [hwv]
      by_cases hd : w ∈ done
      · rw [ite_eq_left (hmem_iff.mpr hd), ite_eq_left hd]
      · rw [ite_eq_right (mt hmem_iff.mp hd), ite_eq_right hd]
    · intro e he
      rcases hinv.edges_sound e he with h1 | ⟨h1, h2, h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, List.mem_append_left _ h2, h3, h4⟩
    · intro w hw_done hw_not hlt_k
      rcases List.mem_append.mp hw_done with h1 | h2
      · exact hinv.edges_new_complete w h1 hw_not hlt_k
      · rw [List.mem_singleton] at h2; subst h2; exact (hw_not hv_in).elim

private theorem niScanList_take_inv {G : Graph} (hG : G.IsSimple) {k u : ℕ}
    {popped : List ℕ} {st : MaoState}
    (hinv0 : MaoScanInv G k u popped [] st) :
    ∀ r ≤ (incNbrList G u).length,
      let st' := niScanList G.n k u st ((incNbrList G u).take r)
      MaoScanInv G k u popped ((incNbrList G u).take r) st' ∧ st'.maxK ≤ st.maxK + r := by
  intro r
  induction r with
  | zero => intro _; exact ⟨by simpa [niScanList] using hinv0, by simp [niScanList]⟩
  | succ r ih =>
    intro hr
    obtain ⟨hinv_r, hmk_r⟩ := ih (by wr_omega)
    have hr_lt : r < (incNbrList G u).length := by wr_omega
    rw [niScanList_take_succ G.n k u st hr_lt, List.take_add_one,
      List.getElem?_eq_getElem hr_lt, Option.toList_some, ← List.getD_eq_getElem _ 0 hr_lt]
    have hmem : (incNbrList G u).getD r 0 ∈ incNbrList G u := by
      rw [List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
    have hadj : G.adj.Adj u ((incNbrList G u).getD r 0) :=
      (mem_incNbrList_iff_adj_of_isSimple hG).mp hmem
    have hnot_done : (incNbrList G u).getD r 0 ∉ (incNbrList G u).take r := by
      intro hmem_take
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem_take
      have hj_lt : j < r := by
        have := List.length_take_of_le (le_of_lt hr_lt); wr_omega
      rw [List.getElem_take] at hj_eq
      rw [List.getD_eq_getElem _ _ hr_lt] at hj_eq
      have hnd := List.nodup_iff_injective_getElem.mp (incNbrList_nodup_of_isSimple hG u)
      have h := congrArg Fin.val (hnd (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨r, hr_lt⟩) hj_eq)
      dsimp only at h; wr_omega
    obtain ⟨hinv', hmk'⟩ := niScanStep_inv hG hinv_r hadj hnot_done
    exact ⟨hinv', by wr_omega⟩

/-- Scan all neighbours of popped vertex `u` in `G`, updating `key`, bucket queue, `out`, and
`ctrl = (outM, maxKey)`. -/
wram_def niScan (moveP : ℕ) (o, nb, n, k, out, head, prev, next, key, vis, ctrl, u) {
  lo := mem[o + u]
  hi := mem[o + u + 1]
  for j in lo .. hi {
    v := mem[nb + j]
    if mem[vis + v] == 0 {
      c := mem[key + v]
      if c < k {
        me := mem[ctrl]
        mem[out + 1 + 1 + me + me] := u
        mem[out + 1 + 1 + me + me + 1] := v
        mem[ctrl] := me + 1
      }
      c1 := c + 1
      mem[key + v] := c1
      x := moveP(head, prev, next, n, v, c)
      if mem[ctrl + 1] < c1 {
        mem[ctrl + 1] := c1
      }
    }
  }
  return 0
}

/-- Argument bundle for `niScan`. -/
structure NiScanArg where
  G : Graph
  k : ℕ
  cap : ℕ
  u : ℕ
  popped : List ℕ
  st : MaoState

/-- Specification of `niScan`. -/
def niScanSpec (w : ℕ) : Spec NiScanArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (out : ℕ) (headP : ℕ) (prevP : ℕ) (nextP : ℕ)
      (keyP : ℕ) (visP : ℕ) (ctrl : ℕ),
    ⌜args = [o, nb, x.G.n, x.k, out, headP, prevP, nextP, keyP, visP, ctrl, x.u] ∧
      x.G.IsSimple ∧ x.G.m ≤ x.cap ∧
      MaoScanInv x.G x.k x.u x.popped [] x.st ∧
      x.G.n < 2 ^ w ∧ x.k < 2 ^ w ∧ out + 1 + 1 + (x.cap + x.cap) < 2 ^ w⌝ *
    Assn.adj o nb x.G.n (incNbrList x.G) *
    Assn.list (out + 1 + 1) (padList (x.cap + x.cap) (edgeCells x.st.es)) *
    Assn.list headP x.st.head * Assn.list prevP x.st.prev * Assn.list nextP x.st.next *
    Assn.list keyP x.st.key * Assn.list visP x.st.vis *
    (ctrl ↦ x.st.es.length) * (ctrl + 1 ↦ x.st.maxK)
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (out : ℕ) (headP : ℕ) (prevP : ℕ) (nextP : ℕ)
      (keyP : ℕ) (visP : ℕ) (ctrl : ℕ),
    let st' := niScanList x.G.n x.k x.u x.st (incNbrList x.G x.u)
    ⌜args = [o, nb, x.G.n, x.k, out, headP, prevP, nextP, keyP, visP, ctrl, x.u] ∧ r = 0⌝ *
    Assn.adj o nb x.G.n (incNbrList x.G) *
    Assn.list (out + 1 + 1) (padList (x.cap + x.cap) (edgeCells st'.es)) *
    Assn.list headP st'.head * Assn.list prevP st'.prev * Assn.list nextP st'.next *
    Assn.list keyP st'.key * Assn.list visP st'.vis *
    (ctrl ↦ st'.es.length) * (ctrl + 1 ↦ st'.maxK)

private theorem assn_adj_eq (o nb n : ℕ) (adj : ℕ → List ℕ) :
    Assn.adj o nb n adj = Assn.list o (offsets n adj) * Assn.list nb (targets n adj) := rfl

set_option maxHeartbeats 400000 in
theorem niScan_meets {w : ℕ} {p : Program} {f moveP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (niScan moveP))
    (hmove : Meets w p moveP ((niMoveBucketSpec w).withCost fun _ _ => 75)) :
    Meets w p f ((niScanSpec w).withCost fun x _ => 200 * (incNbrList x.G x.u).length + 45) := by
  sep_enter x with hG hcap hinv0 hnw hkw houtfit
  have hu : x.u < x.G.n := hinv0.u_lt
  sep_apply assn_adj_eq o nb x.G.n (incNbrList x.G)
  have hlo := length_offsets x.G.n (incNbrList x.G)
  have hO0 : (offsets x.G.n (incNbrList x.G))[x.u]'(by wr_omega) = start (incNbrList x.G) x.u := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
  have hO1 : (offsets x.G.n (incNbrList x.G))[x.u + 1]'(by wr_omega) =
      start (incNbrList x.G) x.u + (incNbrList x.G x.u).length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
  sep_step -- lo := mem[o + u]
  sep_step -- hi := mem[o + u + 1]
  rw [hO0] at hlo_1; rw [hO1] at hhi
  subst hlo_1 hhi
  have hS0 : niScanList x.G.n x.k x.u x.st
      ((incNbrList x.G x.u).take (start (incNbrList x.G) x.u - start (incNbrList x.G) x.u)) = x.st := by
    rw [Nat.sub_self, List.take_zero]; rfl
  sep_apply (congrArg (fun S => Assn.list (out + 1 + 1) (padList (x.cap + x.cap) (edgeCells S.es))) hS0).symm
  sep_apply (congrArg (fun S => Assn.list headP S.head) hS0).symm
  sep_apply (congrArg (fun S => Assn.list prevP S.prev) hS0).symm
  sep_apply (congrArg (fun S => Assn.list nextP S.next) hS0).symm
  sep_apply (congrArg (fun S => Assn.list keyP S.key) hS0).symm
  sep_apply (congrArg (fun S => Assn.list visP S.vis) hS0).symm
  sep_apply (congrArg (fun S => ctrl ↦ S.es.length) hS0).symm
  sep_apply (congrArg (fun S => ctrl + 1 ↦ S.maxK) hS0).symm
  sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let S := niScanList x.G.n x.k x.u x.st ((incNbrList x.G x.u).take (j - start (incNbrList x.G) x.u))
    ⟨[o, nb, x.G.n, x.k, out, headP, prevP, nextP, keyP, visP, ctrl, x.u,
      start (incNbrList x.G) x.u, start (incNbrList x.G) x.u + (incNbrList x.G x.u).length,
      j, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2],
      start (incNbrList x.G) x.u ≤ j,
      180 * (start (incNbrList x.G) x.u + (incNbrList x.G x.u).length - j) + 5,
      [Assn.list o (offsets x.G.n (incNbrList x.G)),
       Assn.list nb (targets x.G.n (incNbrList x.G)),
       Assn.list (out + 1 + 1) (padList (x.cap + x.cap) (edgeCells S.es)),
       Assn.list headP S.head, Assn.list prevP S.prev, Assn.list nextP S.next,
       Assn.list keyP S.key, Assn.list visP S.vis,
       ctrl ↦ S.es.length, ctrl + 1 ↦ S.maxK]⟩)
    with ⟨v_t, c_t, me_t, c1_t, x_t⟩
  · obtain ⟨r, rfl⟩ : ∃ r, j = start (incNbrList x.G) x.u + r :=
      ⟨j - start (incNbrList x.G) x.u, by wr_omega⟩
    have hr : r < (incNbrList x.G x.u).length := by wr_omega
    rw [Nat.add_sub_cancel_left]
    rw [show start (incNbrList x.G) x.u + r + 1 - start (incNbrList x.G) x.u = r + 1 by wr_omega,
      niScanList_take_succ x.G.n x.k x.u x.st hr]
    obtain ⟨hinvS, _⟩ := niScanList_take_inv hG hinv0 r (le_of_lt hr)
    generalize niScanList x.G.n x.k x.u x.st ((incNbrList x.G x.u).take r) = S at hinvS ⊢
    have hlnb : (targets x.G.n (incNbrList x.G)).length = start (incNbrList x.G) x.G.n :=
      length_targets _ _
    have hsu := start_succ (incNbrList x.G) x.u
    have hsn := start_mono (incNbrList x.G) (show x.u + 1 ≤ x.G.n by wr_omega)
    have hNB : (targets x.G.n (incNbrList x.G))[start (incNbrList x.G) x.u + r]'(by wr_omega) =
        (incNbrList x.G x.u).getD r 0 :=
      (List.getD_eq_getElem _ 0 _).symm.trans (targets_getD hu hr)
    wr_set v0 := (incNbrList x.G x.u).getD r 0
    have hv_mem : v0 ∈ incNbrList x.G x.u := by
      rw [show v0 = (incNbrList x.G x.u).getD r 0 from rfl, List.getD_eq_getElem _ _ hr]
      exact List.getElem_mem hr
    have hadj : x.G.adj.Adj x.u v0 := (mem_incNbrList_iff_adj_of_isSimple hG).mp hv_mem
    have hv_lt : v0 < x.G.n := (hG.1.adj_lt hadj).2
    have hnot_done : v0 ∉ (incNbrList x.G x.u).take r := by
      intro hmt
      obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmt
      have hi_lt : i < r := by have := List.length_take_of_le (le_of_lt hr); wr_omega
      rw [List.getElem_take] at hi_eq
      have hnd := List.nodup_iff_injective_getElem.mp (incNbrList_nodup_of_isSimple hG x.u)
      have h := congrArg Fin.val (hnd (a₁ := ⟨i, by wr_omega⟩) (a₂ := ⟨r, hr⟩)
        (hi_eq.trans (List.getD_eq_getElem _ _ hr)))
      dsimp only at h; wr_omega
    have hlV := hinvS.vis_len
    have hlK := hinvS.key_len
    have hlH := hinvS.bkt_inv.head_len
    have hlP := hinvS.bkt_inv.prev_len
    have hlN := hinvS.bkt_inv.next_len
    have hles_le : S.es.length ≤ x.G.m := mao_es_length_le_m hinvS.edges_valid hinvS.edges_nodup
    have hpadE : (padList (x.cap + x.cap) (edgeCells S.es)).length = x.cap + x.cap :=
      length_padList (by rw [length_edgeCells]; wr_omega)
    sep_step -- v := mem[nb + j]
    rw [hNB] at hv; subst hv
    have hvis_get : S.vis[v0]'(by wr_omega) = S.vis.getD v0 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step -- if mem[vis + v] == 0
    · have hvis0 : S.vis.getD v0 0 = 0 := hvis_get ▸ hcond
      have hkey_get : S.key[v0]'(by wr_omega) = S.key.getD v0 0 := (List.getD_eq_getElem _ _ _).symm
      -- Deduce `c + 1 < x.G.n`, `v0 ∈ S.bkt c`, and `S.es.length < x.G.m`!
      have hv_not_pop : v0 ∉ x.popped ++ [x.u] := by
        intro hm; have := hinvS.vis_iff v0 hv_lt; rw [ite_eq_left hm] at this; wr_omega
      have hv_not_p : v0 ∉ x.popped := fun h => hv_not_pop (List.mem_append_left _ h)
      have hv_ne_u : v0 ≠ x.u := fun h => hv_not_pop (List.mem_append_right _ (List.mem_singleton.mpr h))
      wr_set c0 := S.key.getD v0 0
      have hc_eq : c0 = (x.popped.filter fun w => adjBool x.G w v0).length := by
        have h := hinvS.key_eq v0 hv_lt hv_not_pop
        rwa [ite_eq_right hnot_done, Nat.add_zero] at h
      have hc1_lt : c0 + 1 < x.G.n := by
        classical
        have h1 : c0 ≤ x.popped.length := by rw [hc_eq]; exact List.length_filter_le _ _
        have hsub : x.popped.toFinset ⊆ ((Finset.range x.G.n).erase x.u).erase v0 := by
          intro w hw
          have hw' := List.mem_toFinset.mp hw
          refine Finset.mem_erase.mpr ⟨fun h => hv_not_p (h ▸ hw'),
            Finset.mem_erase.mpr ⟨fun h => hinvS.u_not_mem (h ▸ hw'),
              Finset.mem_range.mpr (hinvS.popped_lt w hw')⟩⟩
        have hcard_p : x.popped.length = x.popped.toFinset.card :=
          (List.toFinset_card_of_nodup hinvS.nodup).symm
        have hcard1 := Finset.card_erase_add_one (Finset.mem_range.mpr hu)
        have hcard2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hv_ne_u, Finset.mem_range.mpr hv_lt⟩)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard1
        wr_omega
      have hv_bkt : v0 ∈ S.bkt c0 := (hinvS.bkt_iff c0 (by wr_omega) v0 hv_lt).mpr ⟨hv_not_pop, rfl⟩
      have hnot_sym2 : s(x.u, v0) ∉ S.es.map fun e => s(e.1, e.2) := by
        rw [List.mem_map]
        rintro ⟨e, he, hsym⟩
        rcases hinvS.edges_sound e he with ⟨i, hi, he1, _, _⟩ | ⟨he1, he2_done, _, _⟩
        · have he1_pop : e.1 ∈ x.popped := he1 ▸ List.getElem_mem hi
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hinvS.u_not_mem (h1 ▸ he1_pop)
          · exact hv_not_p (h1 ▸ he1_pop)
        · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hnot_done (h2 ▸ he2_done)
          · exact hv_ne_u (by wr_omega)
      have hles_lt : S.es.length < x.cap :=
        lt_of_lt_of_le (mao_es_length_lt_m_of_new hG.1 hinvS.edges_valid hinvS.edges_nodup hadj hnot_sym2) hcap
      have hmk_lt := hinvS.mk_lt
      sep_step -- c := mem[key + v]
      rw [hkey_get] at hc; subst hc
      unfold niScanStep
      dsimp only
      rw [ite_eq_left hvis0]
      obtain ⟨mb, hmb⟩ : ∃ mb, moveBucketState x.G.n v0 c0 S.head S.prev S.next S.bkt = mb := ⟨_, rfl⟩
      rw [hmb]
      let mbArg : MoveBktArg :=
        { n := x.G.n, v := v0, c := c0, head := S.head, prev := S.prev, next := S.next, bkt := S.bkt }
      have hmb_inv : BucketInv mbArg.n mbArg.head mbArg.prev mbArg.next mbArg.bkt := hinvS.bkt_inv
      clear hinvS hv_mem hadj hnot_done hnot_sym2 hv_not_pop hv_not_p hv_ne_u hc_eq hvis_get hkey_get hvis0
      sep_step -- if c < k
      · rw [ite_eq_left hcond_1]
        sep_step -- seq_assoc
        sep_step -- me := mem[ctrl]
        subst hme
        sep_step -- seq_assoc
        sep_step -- mem[out + 2 + me + me] := u
        sep_step -- seq_assoc
        sep_step -- mem[out + 2 + me + me + 1] := v
        rw [padList_set_two hles_lt x.u v0]
        sep_step -- mem[ctrl] := me + 1
        sep_step -- c1 := c + 1
        sep_step -- mem[key + v] := c1
        sep_step from mbArg -- x := moveP(...)
        dsimp only [mbArg]
        rw [hmb, show (S.es ++ [(x.u, v0)]).length = S.es.length + 1 by simp]
        sep_step -- if mem[ctrl + 1] < c1
        · rw [ite_eq_left hcond_2]
          sep_run
        · rw [ite_eq_right (Nat.not_lt.mpr hcond_2)]
          sep_run
      · rw [ite_eq_right (Nat.not_lt.mpr hcond_1)]
        sep_step -- nop
        sep_step -- c1 := c + 1
        sep_step -- mem[key + v] := c1
        sep_step from mbArg -- x := moveP(...)
        dsimp only [mbArg]
        rw [hmb]
        sep_step -- if mem[ctrl + 1] < c1
        · rw [ite_eq_left hcond_2]
          sep_run
        · rw [ite_eq_right (Nat.not_lt.mpr hcond_2)]
          sep_run
    · have hvis_ne : S.vis.getD v0 0 ≠ 0 := hvis_get ▸ hcond
      unfold niScanStep
      rw [ite_eq_right hvis_ne]
      sep_run
  · rw [Nat.add_sub_cancel_left, List.take_length]
    sep_run
    rw [← assn_adj_eq o nb x.G.n (incNbrList x.G)]
    sep_entail

/-! ## Outer MAO loop (`niMain`) and correctness via `[NI92b]` Theorem 2.2 -/

/-- Remaining sum of degrees of unvisited vertices `v < G.n` (`v ∉ popped`). -/
def remDeg (G : Graph) (popped : List ℕ) : ℕ :=
  ∑ v ∈ (Finset.range G.n).filter (fun v => v ∉ popped), (incNbrList G v).length

private lemma remDeg_nil {G : Graph} (hG : G.IsValid) :
    remDeg G [] = G.m + G.m := by
  have h1 : (Finset.range G.n).filter (fun v => v ∉ ([] : List ℕ)) = Finset.range G.n := by
    ext v; simp
  rw [remDeg, h1]
  have hsum : ∀ k, ∑ v ∈ Finset.range k, (incNbrList G v).length = start (incNbrList G) k := by
    intro k
    induction k with
    | zero => simp [start]
    | succ k ih => rw [Finset.sum_range_succ, ih, start_succ]
  rw [hsum G.n, start_incNbrList_eq hG]

private lemma remDeg_append_singleton (G : Graph) {popped : List ℕ} {u : ℕ}
    (hu : u < G.n) (hu_not : u ∉ popped) :
    remDeg G (popped ++ [u]) + (incNbrList G u).length = remDeg G popped := by
  unfold remDeg
  have hmem : u ∈ (Finset.range G.n).filter (fun v => v ∉ popped) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hu_not⟩
  have heq : (Finset.range G.n).filter (fun v => v ∉ popped ++ [u]) =
      ((Finset.range G.n).filter (fun v => v ∉ popped)).erase u := by
    ext v; simp [Finset.mem_erase, Finset.mem_filter, and_comm, and_left_comm]
  rw [heq, Finset.sum_erase_add _ _ hmem]

/-- Initial `MaoOuterInv` at `popped = []` for any simple graph with `G.n > 0`. -/
private theorem maoOuterInv_init {G : Graph} (hn : 0 < G.n) (k : ℕ) :
    MaoOuterInv G k []
      { head := niInitHead G.n G.n, prev := niInitPrev G.n G.n, next := niInitNext G.n G.n,
        key := List.replicate G.n 0, vis := List.replicate G.n 0,
        bkt := niInitBkt G.n, es := [], maxK := 0 } := by
  refine ⟨Nat.zero_le _, List.nodup_nil, by simp, List.length_replicate, List.length_replicate,
    hn, bucketInv_init hn, ?_, ?_, ?_, ?_, by simp, by simp, List.nodup_nil, by simp, by simp⟩
  · intro v hv; dsimp only; rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  · intro v hv _; dsimp only; rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp
  · intro c hc v hv
    dsimp only
    rw [List.getD_eq_getElem _ _ (by simp [hv])]
    simp only [niInitBkt, List.getElem_replicate, List.not_mem_nil, not_false_eq_true, true_and]
    by_cases h0 : c = 0
    · subst h0; simp [hv]
    · simp [h0, Ne.symm h0]
  · intro v hv _; dsimp only; rw [List.getD_eq_getElem _ _ (by simp [hv])]; simp

/-- Decrementing `mk` when `head[mk] = n` preserves `MaoOuterInv` and `1 ≤ mk`. -/
private theorem maoOuterInv_dec_mk {G : Graph} {k : ℕ} {popped : List ℕ} {st : MaoState}
    (hinv : MaoOuterInv G k popped st) (hlt : popped.length < G.n)
    (hempty : st.head.getD st.maxK 0 = G.n) :
    1 ≤ st.maxK ∧ MaoOuterInv G k popped { st with maxK := st.maxK - 1 } := by
  have hbkt_nil : st.bkt st.maxK = [] := by
    have h := hinv.bkt_inv.head_eq st.maxK hinv.mk_lt
    rw [hempty] at h
    cases hL : st.bkt st.maxK with
    | nil => rfl
    | cons a l =>
      rw [hL, List.headD_cons] at h
      have := hinv.bkt_inv.bkt_lt st.maxK hinv.mk_lt a (by rw [hL]; exact List.mem_cons_self)
      wr_omega
  -- There exists an unvisited vertex `v₀ < G.n`, so `key[v₀] < mk`, hence `1 ≤ mk`.
  have hex_unvis : ∃ v₀ < G.n, v₀ ∉ popped := by
    classical
    by_contra hall; push Not at hall
    have hsub : Finset.range G.n ⊆ popped.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hall v (Finset.mem_range.mp hv))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hinv.nodup] at hle
    wr_omega
  obtain ⟨v₀, hv₀_lt, hv₀_not⟩ := hex_unvis
  have hv₀_le : st.key.getD v₀ 0 ≤ st.maxK := hinv.mk_ge v₀ hv₀_lt hv₀_not
  have hv₀_ne : st.key.getD v₀ 0 ≠ st.maxK := by
    intro heq
    have hm : v₀ ∈ st.bkt st.maxK := (hinv.bkt_iff st.maxK hinv.mk_lt v₀ hv₀_lt).mpr ⟨hv₀_not, heq⟩
    rw [hbkt_nil] at hm; cases hm
  have hmk1 : 1 ≤ st.maxK := by wr_omega
  have hmk_lt' : st.maxK - 1 < G.n := by have := hinv.mk_lt; wr_omega
  refine ⟨hmk1, ⟨hinv.len_le, hinv.nodup, hinv.popped_lt, hinv.key_len, hinv.vis_len, hmk_lt',
    hinv.bkt_inv, hinv.vis_iff, hinv.key_eq, hinv.bkt_iff, ?_, hinv.mao_prefix, hinv.edges_valid,
    hinv.edges_nodup, hinv.edges_sound, hinv.edges_complete⟩⟩
  intro v hv hv_not
  have hle := hinv.mk_ge v hv hv_not
  have hne : st.key.getD v 0 ≠ st.maxK := by
    intro heq
    have hm : v ∈ st.bkt st.maxK := (hinv.bkt_iff st.maxK hinv.mk_lt v hv).mpr ⟨hv_not, heq⟩
    rw [hbkt_nil] at hm; cases hm
  dsimp only; wr_omega

/-- Popping the head `u` of nonempty bucket `mk` transitions from `MaoOuterInv` to `MaoScanInv`
(with `done = []`) and establishes the MAO maximality property for `u`. -/
private theorem maoOuterInv_pop_to_scan {G : Graph} {k : ℕ} {popped : List ℕ} {st : MaoState}
    (hinv : MaoOuterInv G k popped st) (hne : st.head.getD st.maxK 0 ≠ G.n) :
    let u := st.head.getD st.maxK 0
    let nx := st.next.getD u 0
    let head' := st.head.set st.maxK nx
    let prev' := if nx < G.n then st.prev.set nx G.n else st.prev
    let vis' := st.vis.set u 1
    let bkt' := fun d => if d = st.maxK then (st.bkt st.maxK).tail else st.bkt d
    let st1 : MaoState := { st with head := head', prev := prev', vis := vis', bkt := bkt' }
    u < G.n ∧ u ∉ popped ∧ nx ≤ G.n ∧
    (∀ v < G.n, v ∉ popped →
      (popped.filter fun w => adjBool G w v).length ≤ (popped.filter fun w => adjBool G w u).length) ∧
    MaoScanInv G k u popped [] st1 := by
  have hhead_eq := hinv.bkt_inv.head_eq st.maxK hinv.mk_lt
  cases hL : st.bkt st.maxK with
  | nil => rw [hL] at hhead_eq; exact (hne hhead_eq).elim
  | cons u rest =>
    have hu_eq : st.head.getD st.maxK 0 = u := by rw [hhead_eq, hL]; rfl
    have hu_lt : u < G.n := hinv.bkt_inv.bkt_lt st.maxK hinv.mk_lt u (by rw [hL]; exact List.mem_cons_self)
    have ⟨hu_not, hu_key⟩ := (hinv.bkt_iff st.maxK hinv.mk_lt u hu_lt).mp (by rw [hL]; exact List.mem_cons_self)
    obtain ⟨_, hnx_eq, _, hbkt'⟩ := bucketInv_pop hinv.bkt_inv hinv.mk_lt hL
    have hnx_le : st.next.getD u 0 ≤ G.n := by
      rw [hnx_eq]
      cases rest with
      | nil => exact le_rfl
      | cons a l =>
        simp only [List.headD_cons]
        exact Nat.le_of_lt (hinv.bkt_inv.bkt_lt st.maxK hinv.mk_lt a
          (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self))
    have hmax : ∀ v < G.n, v ∉ popped →
        (popped.filter fun w => adjBool G w v).length ≤ (popped.filter fun w => adjBool G w u).length := by
      intro v hv hv_not
      rw [← hinv.key_eq v hv hv_not, ← hinv.key_eq u hu_lt hu_not, hu_key]
      exact hinv.mk_ge v hv hv_not
    simp only [hu_eq]
    refine ⟨hu_lt, hu_not, hnx_le, hmax, ?_⟩
    refine ⟨hu_lt, hu_not, hinv.nodup, hinv.popped_lt, hinv.key_len, by simp [hinv.vis_len],
      hinv.mk_lt, hbkt', ?_, ?_, ?_, ?_, hinv.edges_valid, hinv.edges_nodup,
      fun e he => Or.inl (hinv.edges_sound e he), hinv.edges_complete, by simp⟩
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; rw [list_getD_set_eq (by rw [hinv.vis_len]; exact hv)]; simp
      · rw [list_getD_set_ne (Ne.symm hvu), hinv.vis_iff v hv]
        simp [hvu]
    · intro v hv hv_not
      simp only [List.not_mem_nil, ↓reduceIte, Nat.add_zero]
      exact hinv.key_eq v hv (fun h => hv_not (List.mem_append_left _ h))
    · intro d hd v hv
      by_cases hdm : d = st.maxK
      · subst hdm; simp only [↓reduceIte]
        have hnd : (u :: rest).Nodup := hL ▸ hinv.bkt_inv.bkt_nodup st.maxK hinv.mk_lt
        constructor
        · intro hv_r
          have hv_in : v ∈ st.bkt st.maxK := by rw [hL]; exact List.mem_cons_of_mem _ hv_r
          have ⟨hnp, hkey⟩ := (hinv.bkt_iff st.maxK hinv.mk_lt v hv).mp hv_in
          have hne_u : v ≠ u := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hv_r)
          exact ⟨by simp [hnp, hne_u], hkey⟩
        · rintro ⟨hnp, hkey⟩
          have hv_in : v ∈ st.bkt st.maxK := (hinv.bkt_iff st.maxK hinv.mk_lt v hv).mpr
            ⟨fun h => hnp (List.mem_append_left _ h), hkey⟩
          rw [hL, List.mem_cons] at hv_in
          exact hv_in.resolve_left (fun h => hnp (List.mem_append_right _ (List.mem_singleton.mpr h)))
      · simp only [ite_eq_right hdm, hinv.bkt_iff d hd v hv]
        constructor
        · rintro ⟨hnp, hkey⟩
          refine ⟨?_, hkey⟩
          intro hm; rcases List.mem_append.mp hm with h1 | h2
          · exact hnp h1
          · rw [List.mem_singleton] at h2; subst h2; exact hdm (hkey.symm.trans hu_key)
        · rintro ⟨hnp, hkey⟩
          exact ⟨fun h => hnp (List.mem_append_left _ h), hkey⟩
    · intro v hv hv_not
      exact hinv.mk_ge v hv (fun h => hv_not (List.mem_append_left _ h))

/-- After `niScan` finishes all neighbours of `u`, `MaoScanInv` transitions to `MaoOuterInv` for
`popped ++ [u]`. -/
private theorem maoScanInv_to_outer {G : Graph} (hG : G.IsSimple) {k u : ℕ}
    {popped : List ℕ} {st : MaoState}
    (hinv : MaoScanInv G k u popped (incNbrList G u) st)
    (hmao_prev : ∀ (i : ℕ) (hi : i < popped.length) (v : ℕ), v < G.n → v ∉ popped.take i →
      ((popped.take i).filter fun w => adjBool G w v).length ≤
        ((popped.take i).filter fun w => adjBool G w (popped[i]'hi)).length)
    (hmax_u : ∀ v < G.n, v ∉ popped →
      (popped.filter fun w => adjBool G w v).length ≤ (popped.filter fun w => adjBool G w u).length) :
    MaoOuterInv G k (popped ++ [u]) st := by
  have hnd' : (popped ++ [u]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hinv.nodup, List.nodup_singleton _, fun x hx y hy heq => by
      rw [List.mem_singleton] at hy; subst hy; subst heq; exact hinv.u_not_mem hx⟩
  have hlt' : ∀ w ∈ popped ++ [u], w < G.n := by
    intro w hw; rcases List.mem_append.mp hw with h1 | h2
    · exact hinv.popped_lt w h1
    · rw [List.mem_singleton] at h2; subst h2; exact hinv.u_lt
  have hlen_le' : (popped ++ [u]).length ≤ G.n := by
    classical
    have hsub : (popped ++ [u]).toFinset ⊆ Finset.range G.n := fun w hw =>
      Finset.mem_range.mpr (hlt' w (List.mem_toFinset.mp hw))
    have := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd'] at this
    exact this
  refine ⟨hlen_le', hnd', hlt', hinv.key_len, hinv.vis_len, hinv.mk_lt, hinv.bkt_inv,
    hinv.vis_iff, ?_, hinv.bkt_iff, hinv.mk_ge, ?_, hinv.edges_valid, hinv.edges_nodup, ?_, ?_⟩
  · -- `key_eq`
    intro v hv hv_not
    rw [hinv.key_eq v hv hv_not, List.filter_append, List.length_append]
    congr 1
    by_cases hadj : G.adj.Adj u v
    · have hm : v ∈ incNbrList G u := (mem_incNbrList_iff_adj_of_isSimple hG).mpr hadj
      have hb : adjBool G u v = true := (adjBool_eq_true_iff G u v).mpr hadj
      simp [hm, hb]
    · have hm : v ∉ incNbrList G u := fun h => hadj ((mem_incNbrList_iff_adj_of_isSimple hG).mp h)
      have hb : adjBool G u v = false := Bool.eq_false_iff.mpr (mt (adjBool_eq_true_iff G u v).mp hadj)
      simp [hm, hb]
  · -- `mao_prefix`
    intro i hi v hv hv_not
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < popped.length
    · have htake : (popped ++ [u]).take i = popped.take i := List.take_append_of_le_length (le_of_lt hilt)
      have hget : (popped ++ [u])[i]'(by simp; wr_omega) = popped[i]'hilt := List.getElem_append_left hilt
      rw [htake, hget]
      exact hmao_prev i hilt v hv (htake ▸ hv_not)
    · have hieq : i = popped.length := by wr_omega
      subst hieq
      have htake : (popped ++ [u]).take popped.length = popped := by
        rw [List.take_append_of_le_length le_rfl, List.take_length]
      have hget : (popped ++ [u])[popped.length]'(by simp) = u := by simp
      rw [htake, hget]
      exact hmax_u v hv (htake ▸ hv_not)
  · -- `edges_sound`
    intro e he
    rcases hinv.edges_sound e he with ⟨i, hi, he1, he2_not, hlt_k⟩ | ⟨he1, he2_done, he2_not, hlt_k⟩
    · refine ⟨i, by simp; wr_omega, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact he1
      · rwa [List.take_append_of_le_length (by wr_omega)]
      · rwa [List.take_append_of_le_length (le_of_lt hi)]
    · refine ⟨popped.length, by simp, ?_, ?_, ?_⟩
      · simp [he1]
      · rw [show popped.length + 1 = (popped ++ [u]).length by simp, List.take_length]; exact he2_not
      · rwa [List.take_append_of_le_length le_rfl, List.take_length]
  · -- `edges_complete`
    intro i hi v hv hv_not hadj hlt_k
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < popped.length
    · have hget : (popped ++ [u])[i]'(by simp; wr_omega) = popped[i]'hilt := List.getElem_append_left hilt
      have htake1 : (popped ++ [u]).take (i + 1) = popped.take (i + 1) :=
        List.take_append_of_le_length (by wr_omega)
      have htake0 : (popped ++ [u]).take i = popped.take i :=
        List.take_append_of_le_length (le_of_lt hilt)
      rw [hget] at hadj ⊢; rw [htake1] at hv_not; rw [htake0] at hlt_k
      exact hinv.edges_old_complete i hilt v hv hv_not hadj hlt_k
    · have hieq : i = popped.length := by wr_omega
      subst hieq
      have hget : (popped ++ [u])[popped.length]'(by simp) = u := by simp
      have htake1 : (popped ++ [u]).take (popped.length + 1) = popped ++ [u] := by
        rw [show popped.length + 1 = (popped ++ [u]).length by simp, List.take_length]
      have htake0 : (popped ++ [u]).take popped.length = popped := by
        rw [List.take_append_of_le_length le_rfl, List.take_length]
      rw [hget] at hadj ⊢; rw [htake1] at hv_not; rw [htake0] at hlt_k
      exact hinv.edges_new_complete v ((mem_incNbrList_iff_adj_of_isSimple hG).mpr hadj) hv_not hlt_k

/-- From `MaoOuterInv` at completion (`popped.length = G.n`), `⟨G.n, st.es⟩` is a simple
`k`-sparsifier of `G` with at most `min (k * G.n) G.m` edges (`[NI92b]`, Theorem 2.2). -/
private theorem maoOuterInv_finish {G : Graph} (hG : G.IsSimple) {k : ℕ}
    {popped : List ℕ} {st : MaoState}
    (hinv : MaoOuterInv G k popped st) (hfull : popped.length = G.n) :
    let G' : Graph := ⟨G.n, st.es⟩
    G'.IsSimple ∧ G.IsSparsifier k G' ∧ G'.m ≤ k * G.n ∧ G'.m ≤ G.m := by
  classical
  let G' : Graph := ⟨G.n, st.es⟩
  have hsimp : G'.IsSimple :=
    ⟨fun e he => ⟨(hinv.edges_valid e he).1, (hinv.edges_valid e he).2.1⟩,
     fun e he => (hinv.edges_valid e he).2.2.ne, hinv.edges_nodup⟩
  have hsub : G'.IsSpanningSubgraph G := by
    refine ⟨rfl, hsimp.1, fun u v ⟨_, e, he, hje⟩ => ?_⟩
    have hadj := (hinv.edges_valid e he).2.2
    rcases hje with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  -- Build the MAO bijection `ord : Fin G.n ≃ Fin G.n` from `popped`.
  let toF : Fin G.n → Fin G.n := fun i =>
    ⟨popped[i.1]'(by wr_omega), hinv.popped_lt _ (List.getElem_mem _)⟩
  have htoF_inj : Function.Injective toF := by
    intro i j heq
    have hval : popped[i.1]'(by wr_omega) = popped[j.1]'(by wr_omega) := congrArg Fin.val heq
    have hnd := List.nodup_iff_injective_getElem.mp hinv.nodup
    have := congrArg Fin.val (hnd (a₁ := ⟨i.1, by wr_omega⟩) (a₂ := ⟨j.1, by wr_omega⟩) hval)
    exact Fin.ext this
  let ord : Fin G.n ≃ Fin G.n := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  -- Helper: relate `Finset.filter` on `Fin G.n` with `List.filter` on `popped.take a.1`.
  have hcount_eq : ∀ (a : Fin G.n) (v : ℕ),
      (Finset.univ.filter fun j : Fin G.n => j < a ∧ G.adj.Adj (ord j).1 v).card =
      ((popped.take a.1).filter fun w => adjBool G w v).length := by
    intro a v
    have hnd_take : (popped.take a.1).Nodup := hinv.nodup.sublist (List.take_sublist _ _)
    rw [← List.toFinset_card_of_nodup (hnd_take.filter _)]
    refine Finset.card_bij (fun j _ => (ord j).1) ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, hja, hadj⟩ := Finset.mem_filter.mp hj
      rw [List.mem_toFinset, List.mem_filter, adjBool_eq_true_iff]
      refine ⟨?_, hadj⟩
      have hlt : j.1 < a.1 := Fin.lt_def.mp hja
      have hlen : (popped.take a.1).length = a.1 := List.length_take_of_le (by wr_omega)
      have hget : (popped.take a.1)[j.1]'(by wr_omega) = (ord j).1 := by
        simp only [List.getElem_take]; rfl
      rw [← hget]; exact List.getElem_mem _
    · intro j₁ _ j₂ _ heq
      exact ord.injective (Fin.ext heq)
    · intro w hw
      rw [List.mem_toFinset, List.mem_filter, adjBool_eq_true_iff] at hw
      obtain ⟨hw_take, hadj⟩ := hw
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hw_take
      have hlen : (popped.take a.1).length = a.1 := List.length_take_of_le (by wr_omega)
      have hj_lt : j < a.1 := by wr_omega
      rw [List.getElem_take] at hj_eq
      refine ⟨⟨j, by wr_omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hj_lt, ?_⟩, ?_⟩
      · simpa [ord, toF, hj_eq] using hadj
      · simpa [ord, toF] using hj_eq
  -- Verify `G.IsMAO ord`.
  have hMAO : G.IsMAO ord := by
    intro a x hnot
    unfold Graph.maoRank
    have h1 : (Finset.univ.filter fun j : Fin G.n => j < a ∧ G.adj.Adj (ord j).1 (ord x).1).card =
        ((popped.take a.1).filter fun w => adjBool G w (ord x).1).length := hcount_eq a (ord x).1
    have h2 : (Finset.univ.filter fun j : Fin G.n => j < a ∧ G.adj.Adj (ord j).1 (ord a).1).card =
        ((popped.take a.1).filter fun w => adjBool G w (ord a).1).length := hcount_eq a (ord a).1
    rw [h1, h2]
    have hx_not : (ord x).1 ∉ popped.take a.1 := by
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
      have hlen : (popped.take a.1).length = a.1 := List.length_take_of_le (by wr_omega)
      rw [List.getElem_take] at hj_eq
      have hnd := List.nodup_iff_injective_getElem.mp hinv.nodup
      have hjx := congrArg Fin.val (hnd (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨x.1, by wr_omega⟩) hj_eq)
      dsimp only at hjx
      have hxa : a ≤ x := hnot
      have := Fin.le_def.mp hxa
      wr_omega
    exact hinv.mao_prefix a.1 (by wr_omega) (ord x).1 (ord x).2 hx_not
  -- Verify every MAO edge with `maoRank < k` is in `G'`.
  have hkeep : ∀ a b : Fin G.n, a < b → G.adj.Adj (ord a).1 (ord b).1 →
      G.maoRank ord a b < k → G'.adj.Adj (ord a).1 (ord b).1 := by
    intro a b hab hadj hrk
    have hb_not : (ord b).1 ∉ popped.take (a.1 + 1) := by
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
      have hlen : (popped.take (a.1 + 1)).length = a.1 + 1 := List.length_take_of_le (by wr_omega)
      rw [List.getElem_take] at hj_eq
      have hnd := List.nodup_iff_injective_getElem.mp hinv.nodup
      have hjb := congrArg Fin.val (hnd (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨b.1, by wr_omega⟩) hj_eq)
      dsimp only at hjb
      have := Fin.lt_def.mp hab
      wr_omega
    have hrk' : ((popped.take a.1).filter fun w => adjBool G w (ord b).1).length < k := by
      rw [← hcount_eq a (ord b).1]; exact hrk
    have hmem := hinv.edges_complete a.1 (by wr_omega) (ord b).1 (ord b).2 hb_not hadj hrk'
    exact ⟨hadj.ne, ((ord a).1, (ord b).1), hmem, Or.inl ⟨rfl, rfl⟩⟩
  have hsp : G.IsSparsifier k G' := Graph.isSparsifier_of_isMAO hG.1 hsub hMAO hkeep
  -- Edge count `G'.m ≤ k * G.n` via `Graph.maoSparsifier_m_le`.
  have hm_kn : G'.m ≤ k * G.n := by
    have hnd_e : st.es.Nodup := List.Nodup.of_map _ hinv.edges_nodup
    have hsub_mao : st.es.toFinset ⊆ (G.maoSparsifier ord k).edges.toFinset := by
      intro e he
      have he' := List.mem_toFinset.mp he
      obtain ⟨i, hi, he1, he2_not, hrk'⟩ := hinv.edges_sound e he'
      have ⟨_, he2_lt, hadj⟩ := hinv.edges_valid e he'
      let a : Fin G.n := ⟨i, by wr_omega⟩
      let b : Fin G.n := ord.symm ⟨e.2, he2_lt⟩
      have ha_eq : (ord a).1 = e.1 := he1.symm
      have hb_eq : (ord b).1 = e.2 := congrArg Fin.val (ord.apply_symm_apply ⟨e.2, he2_lt⟩)
      have hab : a < b := by
        by_contra hle; push Not at hle
        have hba : b.1 < a.1 + 1 := by have := Fin.le_def.mp hle; wr_omega
        have hlen : (popped.take (a.1 + 1)).length = a.1 + 1 := List.length_take_of_le (by wr_omega)
        have hm : (ord b).1 ∈ popped.take (a.1 + 1) := by
          have hget : (popped.take (a.1 + 1))[b.1]'(by wr_omega) = (ord b).1 := by
            simp only [List.getElem_take]; rfl
          rw [← hget]; exact List.getElem_mem _
        exact he2_not (hb_eq ▸ hm)
      have hrk : G.maoRank ord a b < k := by
        unfold Graph.maoRank
        rw [hcount_eq a (ord b).1, hb_eq]; exact hrk'
      rw [List.mem_toFinset, Graph.mem_maoSparsifier_edges]
      exact ⟨a, b, hab, by rwa [ha_eq, hb_eq], hrk, Prod.ext ha_eq.symm hb_eq.symm⟩
    calc G'.m = st.es.toFinset.card := (List.toFinset_card_of_nodup hnd_e).symm
      _ ≤ (G.maoSparsifier ord k).edges.toFinset.card := Finset.card_le_card hsub_mao
      _ ≤ (G.maoSparsifier ord k).m := List.toFinset_card_le _
      _ ≤ k * G.n := Graph.maoSparsifier_m_le G ord k
  exact ⟨hsimp, hsp, hm_kn, mao_es_length_le_m hinv.edges_valid hinv.edges_nodup⟩

/-- Core MAO `k`-sparsifier loop on a simple graph's adjacency arrays `(o, nb)`: writes `G'.encode`
at `out` (capacity `2 + 2 * cap`) using `5 * n + 2` zero scratch cells at `s`. -/
wram_def niMain (initP scanP : ℕ) (o, nb, n, k, out, s) {
  if n == 0 {
    mem[out] := 0
    mem[out + 1] := 0
    return 0
  }
  head := s
  prev := head + n
  next := prev + n
  key := next + n
  vis := key + n
  ctrl := vis + n
  x := initP(head, prev, next, n)
  mem[ctrl] := 0
  mem[ctrl + 1] := 0
  step := 0
  while step < n {
    mk := mem[ctrl + 1]
    while mem[head + mk] == n {
      mk := mk - 1
    }
    mem[ctrl + 1] := mk
    u := mem[head + mk]
    nx := mem[next + u]
    mem[head + mk] := nx
    if nx < n {
      mem[prev + nx] := n
    }
    mem[vis + u] := 1
    x := scanP(o, nb, n, k, out, head, prev, next, key, vis, ctrl, u)
    step := step + 1
  }
  mem[out] := n
  mem[out + 1] := mem[ctrl]
  return 0
}

/-- Output assertion for a `k`-sparsifier of `G` stored at `out` within `2 + 2 * cap` words. -/
def sparsifierOutAssn (out cap k : ℕ) (G : Graph) : Assn :=
  ⨆ G' : Graph,
    ⌜G'.IsSimple ∧ G.IsSparsifier k G' ∧ G'.m ≤ k * G.n ∧ G'.m ≤ G.m⌝ *
    Assn.list out G'.encode *
    Assn.block (out + 1 + 1 + (G'.m + G'.m)) (cap + cap - (G'.m + G'.m))

private theorem sparsifierOutAssn_intro {out cap k : ℕ} {G G' : Graph}
    (hsimp : G'.IsSimple) (hsp : G.IsSparsifier k G') (hm_kn : G'.m ≤ k * G.n)
    (hm_m : G'.m ≤ G.m) (hcap : G.m ≤ cap) :
    (out ↦ G'.n) * (out + 1 ↦ G'.m) *
      Assn.list (out + 1 + 1) (padList (cap + cap) (edgeCells G'.edges)) ≤
    sparsifierOutAssn out cap k G * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of G' le_rfl)
  rw [Assn.pure_of_holds ⟨hsimp, hsp, hm_kn, hm_m⟩, one_mul, list_encode_eq out G']
  have h1 := list_padList_le (out + 1 + 1) (cap + cap) (xs := edgeCells G'.edges)
    (by simp only [Graph.m] at hm_m hcap; rw [length_edgeCells]; wr_omega)
  rw [length_edgeCells] at h1
  refine le_trans (Assn.mul_le_mul_of_le le_rfl h1) (le_of_eq (by ac_rfl))

/-- Specification of `niMain`: given a simple graph `G` in `Assn.adj o nb G.n (incNbrList G)`,
`2 + 2 * cap` zero output cells at `out` (`G.m ≤ cap`), and `5 * G.n + 2` zero scratch cells at
`s`, writes `sparsifierOutAssn out cap k G`. -/
def niMainSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, k, cap) args => ⨆ (o : ℕ) (nb : ℕ) (out : ℕ) (s : ℕ),
    ⌜args = [o, nb, G.n, k, out, s] ∧ G.IsSimple ∧ G.m ≤ cap ∧
      k < 2 ^ w ∧ out + 1 + 1 + (cap + cap) < 2 ^ w ∧
      s + G.n + G.n + G.n + G.n + G.n + 1 + 1 < 2 ^ w⌝ *
    Assn.adj o nb G.n (incNbrList G) *
    Assn.list out (List.replicate (1 + 1 + (cap + cap)) 0) *
    Assn.list s (List.replicate (G.n + G.n + G.n + G.n + G.n + 1 + 1) 0)
  post := fun (G, k, cap) args r => ⨆ (o : ℕ) (nb : ℕ) (out : ℕ) (s : ℕ),
    ⌜args = [o, nb, G.n, k, out, s] ∧ r = 0⌝ *
    Assn.adj o nb G.n (incNbrList G) *
    sparsifierOutAssn out cap k G *
    Assn.block s (G.n + G.n + G.n + G.n + G.n + 1 + 1)

/-- Explicit linear step bound for `niMain`. -/
def niMainCost (n m : ℕ) : ℕ := 460 * m + 300 * n + 200

set_option maxHeartbeats 400000 in
theorem niMain_meets {w : ℕ} {p : Program} {f initP scanP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (niMain initP scanP))
    (hinit : Meets w p initP ((niInitSpec w).withCost fun n _ => 55 * n + 20))
    (hscan : Meets w p scanP ((niScanSpec w).withCost fun x _ => 200 * (incNbrList x.G x.u).length + 45)) :
    Meets w p f ((niMainSpec w).withCost fun x _ => niMainCost x.1.n x.1.m) := by
  sep_enter ⟨G, k, cap⟩ with hG hcap hkw houtfit hsfit
  sep_apply list_replicate_split out (1 + 1) (cap + cap)
  sep_apply list_replicate_split out 1 1
  have hrep1 : ∀ a, Assn.list a (List.replicate 1 0) = (a ↦ 0) := fun a => by simp
  sep_apply hrep1 out
  sep_apply hrep1 (out + 1)
  sep_step -- if n == 0
  · -- Empty graph `G.n = 0`: emit `n = 0, m = 0`.
    have hm0 : G.m = 0 := by
      cases hE : G.edges with
      | nil => simp [Graph.m, hE]
      | cons e l => exfalso; have := (hG.1 e (by rw [hE]; exact List.mem_cons_self)).1; wr_omega
    sep_step -- seq_assoc
    sep_step -- seq_assoc
    sep_step -- mem[out] := 0
    sep_step -- mem[out + 1] := 0
    have hG0_simp : ({ n := 0, edges := [] } : Graph).IsSimple :=
      ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩
    have hG0_sp : G.IsSparsifier k ⟨0, []⟩ := by
      refine ⟨⟨hcond.symm, hG0_simp.1, fun u v h => by simp [Graph.adj] at h⟩, fun A B hAB _ => ?_⟩
      refine ⟨by rw [hAB.1, hcond], fun u hu _ _ hadj => ?_⟩
      have := (hG.1.adj_lt hadj).1; wr_omega
    have h0m : (out + 1 ↦ 0) = (out + 1 ↦ ({ n := 0, edges := [] } : Graph).m) := rfl
    sep_apply h0m
    sep_apply (congrArg (Assn.list (out + 1 + 1)) (padList_nil (cap + cap))).symm
    sep_apply sparsifierOutAssn_intro (out := out) (cap := cap) (k := k) (G := G)
      (G' := ⟨0, []⟩) hG0_simp hG0_sp (by simp [Graph.m]) (by simp [Graph.m]) hcap
    sep_apply Assn.list_le_block (a := s) (l := List.replicate (G.n + G.n + G.n + G.n + G.n + 1 + 1) 0)
      List.length_replicate
    sep_run
    · simp only [niMainCost]; wr_omega
  · -- Nonempty graph `G.n > 0`.
    have hn_pos : 0 < G.n := Nat.pos_of_ne_zero hcond
    sep_apply list_replicate_split s (G.n + G.n + G.n + G.n + G.n + 1) 1
    sep_apply list_replicate_split s (G.n + G.n + G.n + G.n + G.n) 1
    sep_apply list_replicate_split s (G.n + G.n + G.n + G.n) G.n
    sep_apply list_replicate_split s (G.n + G.n + G.n) G.n
    sep_apply list_replicate_split s (G.n + G.n) G.n
    sep_apply list_replicate_split s G.n G.n
    sep_apply hrep1 (s + (G.n + G.n + G.n + G.n + G.n))
    sep_apply hrep1 (s + (G.n + G.n + G.n + G.n + G.n + 1))
    sep_apply (congrArg (Assn.list (out + 1 + 1)) (padList_nil (cap + cap))).symm
    sep_step -- skip / seq_assoc after if n == 0
    sep_step -- head := s
    sep_step -- prev := head + n
    sep_step -- next := prev + n
    sep_step -- key := next + n
    sep_step -- vis := key + n
    sep_step -- ctrl := vis + n
    sep_step from G.n -- x := initP(head, prev, next, n)
    sep_step -- mem[ctrl] := 0
    sep_step -- mem[ctrl + 1] := 0
    sep_step -- step := 0
    have hinit_inv := maoOuterInv_init (G := G) hn_pos k
    have hrem0 : remDeg G [] = G.m + G.m := remDeg_nil hG.1
    -- Outer `while step < n` loop.
    sep_while (fun (q : List ℕ × MaoState × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[o, nb, G.n, k, out, s, s, s + G.n, s + G.n + G.n, s + G.n + G.n + G.n,
        s + G.n + G.n + G.n + G.n, s + G.n + G.n + G.n + G.n + G.n,
        q.2.2.1, q.1.length, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
        MaoOuterInv G k q.1 q.2.1,
        230 * remDeg G q.1 + 25 * q.2.1.maxK + 200 * (G.n - q.1.length) + 35,
        [Assn.adj o nb G.n (incNbrList G),
         out ↦ 0, out + 1 ↦ 0,
         Assn.list (out + 1 + 1) (padList (cap + cap) (edgeCells q.2.1.es)),
         Assn.list s q.2.1.head, Assn.list (s + G.n) q.2.1.prev,
         Assn.list (s + G.n + G.n) q.2.1.next, Assn.list (s + G.n + G.n + G.n) q.2.1.key,
         Assn.list (s + G.n + G.n + G.n + G.n) q.2.1.vis,
         s + G.n + G.n + G.n + G.n + G.n ↦ q.2.1.es.length,
         s + G.n + G.n + G.n + G.n + G.n + 1 ↦ q.2.1.maxK]⟩ : SInv))
      (fun q => G.n - q.1.length)
      from ([], { head := niInitHead G.n G.n, prev := niInitPrev G.n G.n,
                  next := niInitNext G.n G.n, key := List.replicate G.n 0,
                  vis := List.replicate G.n 0, bkt := niInitBkt G.n, es := [], maxK := 0 },
            0, 0, 0, 0)
      with ⟨popped, st, x_r, mk_r, u_r, nx_r⟩
    · -- Loop body: `popped.length < G.n`.
      sep_step -- mk := mem[ctrl + 1]
      have hst_mk_lt : st.maxK < st.head.length := by rw [hinv.bkt_inv.head_len]; exact hinv.mk_lt
      -- Inner `while mem[head + mk] == n { maxK := mk - 1 }` loop.
      sep_while (fun (mk_cur : ℕ) =>
        (⟨[o, nb, G.n, k, out, s, s, s + G.n, s + G.n + G.n, s + G.n + G.n + G.n,
          s + G.n + G.n + G.n + G.n, s + G.n + G.n + G.n + G.n + G.n,
          x_r, popped.length, mk_cur, u_r, nx_r],
          MaoOuterInv G k popped { st with maxK := mk_cur } ∧ mk_cur < st.head.length,
          230 * remDeg G popped + 25 * mk_cur + 200 * (G.n - popped.length) + 20,
          [Assn.adj o nb G.n (incNbrList G),
           out ↦ 0, out + 1 ↦ 0,
           Assn.list (out + 1 + 1) (padList (cap + cap) (edgeCells st.es)),
           Assn.list s st.head, Assn.list (s + G.n) st.prev,
           Assn.list (s + G.n + G.n) st.next, Assn.list (s + G.n + G.n + G.n) st.key,
           Assn.list (s + G.n + G.n + G.n + G.n) st.vis,
           s + G.n + G.n + G.n + G.n + G.n ↦ st.es.length,
           s + G.n + G.n + G.n + G.n + G.n + 1 ↦ st.maxK]⟩ : SInv))
        (fun mk_cur => mk_cur) from st.maxK with mk_cur
      · have hhead_len := hinv_1.bkt_inv.head_len
        have hmk_lt := hinv_1.mk_lt
        have hget : st.head[mk_cur]'(by wr_omega) = st.head.getD mk_cur 0 :=
          (List.getD_eq_getElem _ _ _).symm
        have hempty : st.head.getD mk_cur 0 = G.n := hget ▸ hcond_2
        obtain ⟨hmk1, hinv_dec⟩ := maoOuterInv_dec_mk hinv_1 hcond_1 hempty
        -- expose `1 ≤ mk_cur` from the struct update
        dsimp only at hmk1
        sep_step -- mk := mk - 1
      · -- Inner `while` exited: `head[mk_cur] ≠ n`.
        have hhead_len : st.head.length = G.n := hinv_1.bkt_inv.head_len
        have hprev_len : st.prev.length = G.n := hinv_1.bkt_inv.prev_len
        have hnext_len : st.next.length = G.n := hinv_1.bkt_inv.next_len
        have Hvis_len : st.vis.length = G.n := hinv_1.vis_len
        have hmk_lt : mk_cur < G.n := hinv_1.mk_lt
        have hget : st.head[mk_cur]'(by wr_omega) = st.head.getD mk_cur 0 :=
          (List.getD_eq_getElem _ _ _).symm
        have hne_n : st.head.getD mk_cur 0 ≠ G.n := hget ▸ hcond_2
        obtain ⟨hu_lt, hu_not, hnx_le, hmax_u, hscan_inv⟩ := maoOuterInv_pop_to_scan hinv_1 hne_n
        wr_set u0 := st.head.getD mk_cur 0
        wr_set nx0 := st.next.getD u0 0
        have hget_nx : st.next[u0]'(by wr_omega) = nx0 := (List.getD_eq_getElem _ _ _).symm
        sep_step -- mem[ctrl + 1] := mk
        sep_step -- u := mem[head + mk]
        rw [hget] at hu; subst hu
        sep_step -- nx := mem[next + u]
        rw [hget_nx] at hnx; subst hnx
        sep_step -- mem[head + mk] := nx
        obtain ⟨st1, hst1⟩ : ∃ st1 : MaoState,
            st1 = { st with
              head := st.head.set mk_cur nx0,
              prev := if nx0 < G.n then st.prev.set nx0 G.n else st.prev,
              vis := st.vis.set u0 1,
              bkt := fun d => if d = mk_cur then (st.bkt mk_cur).tail else st.bkt d,
              maxK := mk_cur } := ⟨_, rfl⟩
        have hst1_head : st1.head = st.head.set mk_cur nx0 := by rw [hst1]
        have hst1_prev : st1.prev = if nx0 < G.n then st.prev.set nx0 G.n else st.prev := by rw [hst1]
        have hst1_next : st1.next = st.next := by rw [hst1]
        have hst1_key : st1.key = st.key := by rw [hst1]
        have hst1_vis : st1.vis = st.vis.set u0 1 := by rw [hst1]
        have hst1_es : st1.es = st.es := by rw [hst1]
        have hst1_mk : st1.maxK = mk_cur := by rw [hst1]
        rw [← hst1] at hscan_inv
        have hscan_res := niScanList_take_inv hG hscan_inv (incNbrList G u0).length le_rfl
        rw [List.take_length] at hscan_res
        obtain ⟨hscan_end, hmk_end⟩ := hscan_res
        rw [hst1_mk] at hmk_end
        have houter_next := maoScanInv_to_outer hG hscan_end hinv_1.mao_prefix hmax_u
        have hrem_eq := remDeg_append_singleton G hu_lt hu_not
        have hlen_next : (popped ++ [u0]).length = popped.length + 1 := by simp
        obtain ⟨st2, hst2_eq⟩ : ∃ st2, niScanList G.n k u0 st1 (incNbrList G u0) = st2 := ⟨_, rfl⟩
        rw [hst2_eq] at houter_next hmk_end
        have hdeg_le : (incNbrList G u0).length ≤ remDeg G popped := by wr_omega
        let scArg : NiScanArg :=
          { G := G, k := k, cap := cap, u := u0, popped := popped, st := st1 }
        have hsc_G : scArg.G.IsSimple := hG
        have hsc_inv : MaoScanInv scArg.G scArg.k scArg.u scArg.popped [] scArg.st := hscan_inv
        clear hinit_inv hrem0 hrep1 hinv hinv_1 hscan_inv hscan_end hmax_u hne_n hget hget_nx hst1 hcond_2 hst_mk_lt
        sep_step -- if nx < n
        · sep_step -- mem[prev + nx] := n
          have hP1 : st.prev.set nx0 G.n = st1.prev := by rw [hst1_prev, ite_eq_left hcond_2]
          rw [hP1, ← hst1_head, ← hst1_next, ← hst1_key, ← hst1_es, ← hst1_mk]
          sep_step -- mem[vis + u] := 1
          rw [← hst1_vis]
          sep_step from scArg
          dsimp only [scArg]
          rw [hst2_eq]
          sep_step -- step := step + 1
          sep_exists (popped ++ [u0], st2, 0, mk_cur, u0, nx0)
        · have hP1 : st.prev = st1.prev := by rw [hst1_prev, ite_eq_right (Nat.not_lt.mpr hcond_2)]
          rw [hP1, ← hst1_head, ← hst1_next, ← hst1_key, ← hst1_es, ← hst1_mk]
          sep_step -- nop
          sep_step -- mem[vis + u] := 1
          rw [← hst1_vis]
          sep_step from scArg
          dsimp only [scArg]
          rw [hst2_eq]
          sep_step -- step := step + 1
          sep_exists (popped ++ [u0], st2, 0, mk_cur, u0, nx0)
    · -- Outer `while` exited: `popped.length = G.n`.
      have hfull : popped.length = G.n := by have := hinv.len_le; wr_omega
      obtain ⟨hsimp, hsp, hm_kn, hm_m⟩ := maoOuterInv_finish hG hinv hfull
      sep_step -- mem[out] := n
      sep_step -- mem[out + 1] := mem[ctrl]
      have hm_eq : st.es.length = ({ n := G.n, edges := st.es } : Graph).m := rfl
      rw [hm_eq]
      sep_apply sparsifierOutAssn_intro (out := out) (cap := cap) (k := k) (G := G)
        (G' := ⟨G.n, st.es⟩) hsimp hsp hm_kn hm_m hcap
      -- Collapse scratch lists back to `Assn.block s (5 * G.n + 2)`.
      sep_apply Assn.list_le_block (a := s) hinv.bkt_inv.head_len
      sep_apply Assn.list_le_block (a := s + G.n) hinv.bkt_inv.prev_len
      sep_apply Assn.list_le_block (a := s + G.n + G.n) hinv.bkt_inv.next_len
      sep_apply Assn.list_le_block (a := s + G.n + G.n + G.n) hinv.key_len
      sep_apply Assn.list_le_block (a := s + G.n + G.n + G.n + G.n) hinv.vis_len
      have hpt1 : ∀ a v, (a ↦ v) ≤ Assn.block a 1 := fun a v => by
        have := Assn.list_le_block (a := a) (l := [v]) rfl; simpa using this
      sep_apply hpt1 (s + G.n + G.n + G.n + G.n + G.n) ({ n := G.n, edges := st.es } : Graph).m
      sep_apply hpt1 (s + G.n + G.n + G.n + G.n + G.n + 1) st.maxK
      have hblk_merge :
          Assn.block s G.n * Assn.block (s + G.n) G.n * Assn.block (s + G.n + G.n) G.n *
          Assn.block (s + G.n + G.n + G.n) G.n * Assn.block (s + G.n + G.n + G.n + G.n) G.n *
          Assn.block (s + G.n + G.n + G.n + G.n + G.n) 1 *
          Assn.block (s + G.n + G.n + G.n + G.n + G.n + 1) 1 ≤
          Assn.block s (G.n + G.n + G.n + G.n + G.n + 1 + 1) := by
        simp only [Assn.block_add, Nat.add_assoc, mul_assoc]; exact le_rfl
      sep_apply hblk_merge
      sep_run
    · simp only [hrem0, niMainCost, List.length_nil]
      sep_entail

/-! ## Top-level Nagamochi–Ibaraki `k`-sparsifier (`niSparsifier`) for arbitrary valid graphs -/

/-- Exact scratch + output tank size allocated by `niSparsifier`: `8 * n + 13 * m + 8` words. -/
def niSparsifierTank (n m : ℕ) : ℕ :=
  (1 + 1 + (m + m)) +
  (n + 1 + (m + m) + (m + m)) +
  (1 + 1 + (m + m) + m + n) +
  (n + 1 + (m + m) + (m + m)) +
  (n + n + n + n + n + 1 + 1)

/-- Top-level deterministic Nagamochi–Ibaraki `k`-sparsifier (`[NI92b]`, Theorem 2.2; Korhonen,
Lemma 3.7, `the:nispars`): from `G.encode` at `g`, integer `k`, and tank at `h`, writes a simple
`k`-sparsifier `G'.encode` at `h` with `G'.m ≤ k * G.n` and `G'.m ≤ G.m`, returning the end of the
allocated region `h + niSparsifierTank G.n G.m`, in `O(G.size + 1)` time (independent of `k`). -/
wram_def niSparsifier (incP shadP mainP : ℕ) (g, k, h) {
  n := mem[g]
  m := mem[g + 1]
  m2 := m + m
  h1 := h + 1 + 1 + m2
  h2 := incP(g, h1)
  h3 := shadP(h1, h1 + n + 1, h1 + n + 1 + m2, n, m, h2)
  h4 := incP(h2, h3)
  x := mainP(h3, h3 + n + 1, n, k, h, h4)
  return h3 + n + 1 + m2 + m2 + n + n + n + n + n + 1 + 1
}

/-- Output assertion for `niSparsifier`: `G'.encode` at `h` for a simple `k`-sparsifier `G'` of
`G` with `G'.m ≤ k * G.n` and `G'.m ≤ G.m`, followed by reclaimable scratch up to
`h + niSparsifierTank G.n G.m`. -/
def niSparsifierAssn (h k : ℕ) (G : Graph) : Assn :=
  ⨆ G' : Graph,
    ⌜G'.IsSimple ∧ G.IsSparsifier k G' ∧ G'.m ≤ k * G.n ∧ G'.m ≤ G.m⌝ *
    Assn.list h G'.encode *
    Assn.block (h + 1 + 1 + (G'.m + G'.m)) (niSparsifierTank G.n G.m - (1 + 1 + (G'.m + G'.m)))

/-- Specification of `niSparsifier`: works for any valid graph `G` (`G.IsValid`) and any `k < 2 ^ w`,
allocating `niSparsifierTank G.n G.m` words from the tank at `h`. -/
def niSparsifierSpec (w : ℕ) : Spec (Graph × ℕ × ℕ) where
  pre := fun (G, k, r) args => ⨆ (g : ℕ) (h : ℕ),
    ⌜args = [g, k, h] ∧ G.IsValid ∧ g + 1 + 1 < 2 ^ w ∧ k < 2 ^ w ∧
      h + niSparsifierTank G.n G.m < 2 ^ w⌝ *
    Assn.list g G.encode * Assn.tank h (niSparsifierTank G.n G.m + r)
  post := fun (G, k, r) args ret => ⨆ (g : ℕ) (h : ℕ),
    ⌜args = [g, k, h] ∧ ret = h + niSparsifierTank G.n G.m⌝ *
    Assn.list g G.encode * niSparsifierAssn h k G *
    Assn.tank (h + niSparsifierTank G.n G.m) r

/-- Explicit linear step bound for `niSparsifier` (independent of `k`). -/
def niSparsifierCost (n m : ℕ) : ℕ := 1300 * m + 600 * n + 800

private lemma isSparsifier_of_simpleShadow {G G_s G' : Graph} {origE : List ℕ} {k : ℕ}
    (hsh : IsSimpleShadow G G_s origE) (hsp : G_s.IsSparsifier k G') :
    G.IsSparsifier k G' := by
  refine ⟨⟨hsp.1.1.trans hsh.1, hsp.1.2.1, fun u v h => hsh.2.2.1 ▸ hsp.1.2.2 u v h⟩,
    fun A B hAB hord => ?_⟩
  have h1 := hsp.2 A B hAB hord
  exact ⟨by rw [← hsh.1]; exact h1.1, fun u hu v hv hadj => h1.2 u hu v hv (hsh.2.2.1.symm ▸ hadj)⟩

theorem niSparsifier_meets {w : ℕ} {p : Program} {f incP shadP mainP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (niSparsifier incP shadP mainP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hshad : Meets w p shadP ((simpleShadowSpec w).withCost fun x _ => simpleShadowCost x.1.n x.1.m))
    (hmain : Meets w p mainP ((niMainSpec w).withCost fun x _ => niMainCost x.1.n x.1.m)) :
    Meets w p f ((niSparsifierSpec w).withCost fun x _ => niSparsifierCost x.1.n x.1.m) := by
  sep_enter ⟨G, k, r⟩ with hvalid hgfit hkw hfit
  have hT_def : niSparsifierTank G.n G.m =
      (1 + 1 + (G.m + G.m)) +
      (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.m + G.n) +
      (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (G.n + G.n + G.n + G.n + G.n + 1 + 1) := rfl
  -- Carve out the initial `2 + 2 * G.m` output buffer at `h`, leaving a tank at `h + 2 + 2 * G.m`.
  sep_apply Assn.tank_take h (1 + 1 + (G.m + G.m))
    ((G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
     (1 + 1 + (G.m + G.m) + G.m + G.n) +
     (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
     (G.n + G.n + G.n + G.n + G.n + 1 + 1) + r)
  sep_apply list_encode_eq g G
  sep_step -- n := mem[g]
  sep_step -- m := mem[g + 1]
  sep_step -- m2 := m + m
  sep_step -- h1 := h + 1 + 1 + m2
  sep_apply (list_encode_eq g G).symm
  -- Step 1: `h2 := incP(g, h1)`
  sep_step from (G, (1 + 1 + (G.m + G.m) + G.m + G.n) +
      (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (G.n + G.n + G.n + G.n + G.n + 1 + 1) + r)
  -- Step 2: `h3 := shadP(h1, h1 + n + 1, h1 + n + 1 + m2, n, m, h2)`
  sep_step from (G, (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (G.n + G.n + G.n + G.n + G.n + 1 + 1) + r)
  -- Unpack `simpleShadowAssn h2 G` to get `G_s.encode` at `h2`.
  have hsh_unp : simpleShadowAssn (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m)) G =
      ⨆ (G_s : Graph) (origE : List ℕ),
        ⌜IsSimpleShadow G G_s origE ∧ G_s.m ≤ G.m⌝ *
        Assn.list (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m)) G_s.encode *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G_s.m + G_s.m))
          (G.m + G.m - (G_s.m + G_s.m)) *
        Assn.list (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m)) origE *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m) + G_s.m)
          (G.m - G_s.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m) + G.m) G.n := rfl
  sep_apply hsh_unp
  have hGs_n : G_s.n = G.n := h_1.1
  have hGs_simp : G_s.IsSimple := h_1.2.1
  have hGs_valid : G_s.IsValid := hGs_simp.1
  -- Step 3: `h4 := incP(h2, h3)` on `G_s`!
  have hrem_split : (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (G.n + G.n + G.n + G.n + G.n + 1 + 1) + r =
      (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)) +
      ((G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1) +
       ((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) + r) := by wr_omega
  sep_step from (G_s, (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1) +
      ((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) + r)
  -- Carve `5 * G_s.n + 2` zero scratch cells at `h4` for `niMain`, leaving extra slack + `r`.
  sep_apply Assn.tank_take
    (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.m + G.n) + (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)))
    (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1)
    (((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) + r)
  -- Unpack `incAssn` of `G_s` into `Assn.adj` + `eb` list.
  sep_apply incAssn_eq _ _ _ G_s
  -- Step 4: `x := mainP(h3, h3 + n + 1, n, k, h, h4)`!
  sep_step from (G_s, k, G.m)
  -- Unpack `sparsifierOutAssn h G.m k G_s` to get `G'`.
  have hsp_unp : sparsifierOutAssn h G.m k G_s =
      ⨆ G' : Graph,
        ⌜G'.IsSimple ∧ G_s.IsSparsifier k G' ∧ G'.m ≤ k * G_s.n ∧ G'.m ≤ G_s.m⌝ *
        Assn.list h G'.encode *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) := rfl
  sep_apply hsp_unp
  -- Carve the slack `4 * (G.m - G_s.m)` from the remaining tank so the post-tank starts at `h + niSparsifierTank G.n G.m`.
  sep_apply Assn.tank_take
    (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.m + G.n) + (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)) +
      (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1))
    ((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) r
  -- Merge all scratch blocks between `h + 2 + 2 * G'.m` and `h + niSparsifierTank G.n G.m` into one block.
  sep_apply incAssn_eq_lists _ _ _ G
  sep_apply assn_adj_eq _ _ G_s.n (incNbrList G_s)
  -- Convert every scratch list into `Assn.block` of its exact length:
  sep_apply Assn.list_le_block (length_offsets G.n (incNbrList G))
  sep_apply Assn.list_le_block (length_targets_incNbrList hvalid)
  sep_apply Assn.list_le_block (length_targets_incEidList hvalid)
  sep_apply list_encode_eq _ G_s
  have hpt1 : ∀ a v, (a ↦ v) ≤ Assn.block a 1 := fun a v => by
    have := Assn.list_le_block (a := a) (l := [v]) rfl; simpa using this
  sep_apply hpt1 (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m)) G_s.n
  sep_apply hpt1 (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1) G_s.m
  sep_apply Assn.list_le_block (a := h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1)
    (show (edgeCells G_s.edges).length = G_s.m + G_s.m from length_edgeCells G_s.edges)
  sep_apply Assn.list_le_block h_1.2.2.2.1
  sep_apply Assn.list_le_block (length_offsets G_s.n (incNbrList G_s))
  sep_apply Assn.list_le_block (length_targets_incNbrList hGs_simp.1)
  sep_apply Assn.list_le_block (length_targets_incEidList hGs_simp.1)
  sep_apply Assn.list_le_block
    (a := h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
      (1 + 1 + (G.m + G.m) + G.m + G.n) + (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)) +
      (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1))
    (l := List.replicate ((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) 0)
    List.length_replicate
  -- Combine contiguous blocks via `Assn.block_add`:
  have hsp_G : G.IsSparsifier k G' := isSparsifier_of_simpleShadow h_1 h_4
  have hG'_kn' : G'.m ≤ k * G.n := hGs_n ▸ h_6
  have hG'_m' : G'.m ≤ G.m := h_7.trans h_2
  -- Step the final `return`.
  sep_run
  · -- Prove `niSparsifierAssn h k G` by collapsing contiguous blocks!
    have hmerge :
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (G.m + G.m - (G'.m + G'.m)) *
        Assn.block (h + 1 + 1 + (G.m + G.m)) (G.n + 1) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1) (G.m + G.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m)) (G.m + G.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m)) 1 *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1) 1 *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1) (G_s.m + G_s.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G_s.m + G_s.m))
          (G.m + G.m - (G_s.m + G_s.m)) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m)) G_s.m *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m) + G_s.m)
          (G.m - G_s.m) *
        Assn.block (h + 1 + 1 + (G.m + G.m) + G.n + 1 + (G.m + G.m) + (G.m + G.m) + 1 + 1 + (G.m + G.m) + G.m) G.n *
        Assn.block (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.m + G.n)) (G_s.n + 1) *
        Assn.block (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.m + G.n) + G_s.n + 1) (G_s.m + G_s.m) *
        Assn.block (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.m + G.n) + G_s.n + 1 + (G_s.m + G_s.m)) (G_s.m + G_s.m) *
        Assn.block (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.m + G.n) + (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)))
          (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1) *
        Assn.block (h + (1 + 1 + (G.m + G.m)) + (G.n + 1 + (G.m + G.m) + (G.m + G.m)) +
          (1 + 1 + (G.m + G.m) + G.m + G.n) + (G_s.n + 1 + (G_s.m + G_s.m) + (G_s.m + G_s.m)) +
          (G_s.n + G_s.n + G_s.n + G_s.n + G_s.n + 1 + 1))
          ((G.m + G.m + (G.m + G.m)) - (G_s.m + G_s.m + (G_s.m + G_s.m))) ≤
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (niSparsifierTank G.n G.m - (1 + 1 + (G'.m + G'.m))) := by
      have hjoin : ∀ a b c d, b = a + c → Assn.block a c * Assn.block b d = Assn.block a (c + d) := by
        intro a b c d hb; subst hb; exact (Assn.block_add a c d).symm
      repeat' (rw [hjoin _ _ _ _ (by wr_omega)])
      refine le_of_eq (congrArg (Assn.block _) ?_)
      simp only [niSparsifierTank]; wr_omega
    have hgoal : Assn.list h G'.encode *
        Assn.block (h + 1 + 1 + (G'.m + G'.m)) (niSparsifierTank G.n G.m - (1 + 1 + (G'.m + G'.m))) ≤
        niSparsifierAssn h k G := by
      refine le_trans ?_ (Assn.le_iSup_of G' le_rfl)
      rw [Assn.pure_of_holds ⟨h_3, hsp_G, hG'_kn', hG'_m'⟩, one_mul]
    sep_apply hmerge
    sep_apply hgoal
    sep_entail
    simp only [niSparsifierCost, incBuildCost, simpleShadowCost, niMainCost]; wr_omega

/-! ## Module and non-vacuity linking theorem -/

/-- The Nagamochi–Ibaraki `k`-sparsifier module: `niInit`, `niMoveBucket`, `niScan`, `niMain`,
and `niSparsifier`. Link alongside `MinorDecomp.Wram.wramGraphMod` and `WordRAM.Std.arrayMod`. -/
def niSparsifierMod : Module String :=
  ⟨[("niInit", fun _ => niInit),
    ("niMoveBucket", fun _ => niMoveBucket),
    ("niScan", fun idx => niScan (idx "niMoveBucket")),
    ("niMain", fun idx => niMain (idx "niInit") (idx "niScan")),
    ("niSparsifier", fun idx => niSparsifier (idx "incBuild") (idx "simpleShadow") (idx "niMain"))]⟩

theorem niSparsifierMod_noRand : niSparsifierMod.NoRand := by
  unfold niSparsifierMod; wram_no_rand

end MinorDecomp
