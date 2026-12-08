module

public import MinorDecomp.Rim.Defs
public import MinorDecomp.Wram.Module
public import WordRAM.Std.Bfs
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-time preprocessing for Theorem 9.1's clearing sweep

This file implements and verifies the linear-time preprocessing module `sweepPrepMod`
(Section 9 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*):

1. `buildRimAug`: given `S.encode` at `a`, writes `(rimAugGraph S.graph S.sites).encode` at `h`
   in `O(S.size + 1)` time and `2 + 2 * (J.m + 2 * |Ω|)` cells.
2. `revDistOrder`: given the BFS distance array `D` from `outerHub J = J.n` on the simple shadow
   `F₀_simp` of `F₀ = rimAugGraph J Ω`, bucket-sorts `0 .. n₀ - 1` by decreasing distance in
   `O(n₀ + 1)` time to produce a permutation `ord` and its inverse `pos` with `ord[n₀ - 1] = J.n`
   such that every suffix `U_t = {v < n₀ | t ≤ pos[v]}` is connected in `F₀`
   (`RevDistOrder`, `suffixFinset_connected_residual`).
3. `computeLastPos`: given the CSR adjacency arrays of `F₀_simp` and `pos`, computes in
   `O(n₀ + m₀ + 1)` time `lastPos[u] = max { pos[v] | F₀.adj.Adj u v }`, which tests in `O(1)`
   time whether an exposed vertex `u` has an `F₀`-neighbour in the hidden suffix `U_t`
   (`RevDistOrder.lastPos_iff`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## Reverse BFS-distance ordering and suffix connectivity -/

/-- The suffix vertex set `U_t = {v < n | t ≤ pos[v]}` of a vertex ordering with inverse `pos`. -/
def suffixFinset (pos : List ℕ) (n t : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun v => t ≤ pos.getD v 0

/-- Specification of a reverse BFS-distance vertex ordering `(ord, pos)` of a connected graph `F`
rooted at `s`, together with the last-neighbour table `lastPos`. -/
structure RevDistOrder (F : Graph) (s : ℕ) (ord pos lastPos : List ℕ) : Prop where
  ord_len : ord.length = F.n
  pos_len : pos.length = F.n
  lastPos_len : lastPos.length = F.n
  ord_lt : ∀ i < F.n, ord.getD i 0 < F.n
  pos_lt : ∀ v < F.n, pos.getD v 0 < F.n
  pos_ord : ∀ i < F.n, pos.getD (ord.getD i 0) 0 = i
  ord_pos : ∀ v < F.n, ord.getD (pos.getD v 0) 0 = v
  last_eq : 0 < F.n → ord.getD (F.n - 1) 0 = s
  suffix_conn : ∀ t < F.n, F.IsConnectedSet (suffixFinset pos F.n t : Set ℕ)
  lastPos_lt : ∀ u < F.n, lastPos.getD u 0 < F.n
  lastPos_iff : ∀ t < F.n, ∀ u < F.n, pos.getD u 0 < t →
    ((∃ w < F.n, t ≤ pos.getD w 0 ∧ F.adj.Adj u w) ↔ t ≤ lastPos.getD u 0)

theorem suffixFinset_succ {F : Graph} {s : ℕ} {ord pos lastPos : List ℕ}
    (hO : RevDistOrder F s ord pos lastPos) {t : ℕ} (ht : t < F.n) :
    suffixFinset pos F.n (t + 1) = (suffixFinset pos F.n t).erase (ord.getD t 0) := by
  ext v
  simp only [suffixFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hv, hpos⟩
    refine ⟨?_, hv, by wr_omega⟩
    intro heq
    subst heq
    have := hO.pos_ord t ht
    wr_omega
  · rintro ⟨hne, hv, hpos⟩
    refine ⟨hv, ?_⟩
    by_contra hlt
    have heq : pos.getD v 0 = t := by wr_omega
    have := hO.ord_pos v hv
    rw [heq] at this
    exact hne this.symm

theorem suffixFinset_last {F : Graph} {s : ℕ} {ord pos lastPos : List ℕ}
    (hO : RevDistOrder F s ord pos lastPos) (hn : 0 < F.n) :
    suffixFinset pos F.n (F.n - 1) = {s} := by
  ext v
  simp only [suffixFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hpos⟩
    have hlt := hO.pos_lt v hv
    have heq : pos.getD v 0 = F.n - 1 := by wr_omega
    have h1 := hO.ord_pos v hv
    rw [heq, hO.last_eq hn] at h1
    exact h1.symm
  · rintro rfl
    have hv : v < F.n := by rw [← hO.last_eq hn]; exact hO.ord_lt (F.n - 1) (by wr_omega)
    have hpv : pos.getD v 0 = F.n - 1 := by
      rw [← hO.last_eq hn]; exact hO.pos_ord (F.n - 1) (by wr_omega)
    exact ⟨hv, by wr_omega⟩

/-- Every suffix `U_t ⊆ V_F` of a `RevDistOrder` remains connected in `residualGraph F V_F`. -/
theorem suffixFinset_connected_residual {F : Graph} {s : ℕ} {ord pos lastPos : List ℕ}
    (hO : RevDistOrder F s ord pos lastPos) {t : ℕ} (ht : t < F.n) {V_F : Finset ℕ}
    (hsub : suffixFinset pos F.n t ⊆ V_F) :
    (residualGraph F V_F).IsConnectedSet (suffixFinset pos F.n t : Set ℕ) := by
  have hc := hO.suffix_conn t ht
  refine { nonempty := hc.nonempty, preconnected := fun a b => ?_ }
  obtain ⟨p⟩ := hc.preconnected a b
  refine ⟨p.map ⟨id, fun {x y} hxy => ?_⟩⟩
  exact (residualGraph_adj_iff.mpr ⟨hsub x.2, hsub y.2, hxy⟩)

/-! ## Bridging `BfsDist` on `incNbrList F_simp` to graph distances -/

private lemma mem_incNbrList_iff_adj {F : Graph} (hS : F.IsSimple) {u v : ℕ} :
    v ∈ incNbrList F u ↔ F.adj.Adj u v := by
  constructor
  · intro hv
    simp only [incNbrList, List.mem_map] at hv
    obtain ⟨⟨v', eid⟩, hmem, rfl⟩ := hv
    have hinc := (mem_incidences_iff (G := F) (u := u) (v := v') (j := eid)).mp hmem
    obtain ⟨hjm, hJ⟩ := hinc
    have hne : u ≠ v' := by
      intro heq; subst heq
      have hloop := hS.2.1 (F.edges.getD eid (0, 0)) (by
        rw [List.getD_eq_getElem _ _ hjm]; exact List.getElem_mem hjm)
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> wr_omega
    exact ⟨hne, F.edges.getD eid (0, 0), by
      rw [List.getD_eq_getElem _ _ hjm]; exact List.getElem_mem hjm, hJ⟩
  · rintro ⟨_, e, he, hJ⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [incNbrList, List.mem_map]
    refine ⟨(v, j), (mem_incidences_iff (G := F) (u := u) (v := v) (j := j)).mpr ⟨hj, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hj]; exact hJ

private lemma path_of_walk_adj {F : Graph} (hS : F.IsSimple) {s v : ℕ}
    (hs : s < F.n) (p : F.adj.Walk s v) :
    ∃ k, WordRAM.Std.Path (incNbrList F) s v k := by
  induction p with
  | nil => exact ⟨0, .refl⟩
  | @cons a b c hab pbc ih =>
    have hb : b < F.n := by
      obtain ⟨_, e, he, hJ⟩ := hab
      have hv := hS.1 e he
      rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv.2; exact hv.1
    obtain ⟨k, hk⟩ := ih hb
    -- Reverse induction: build Path from a to c by prepending a -> b
    have hpre : ∀ {x : ℕ} {m : ℕ}, WordRAM.Std.Path (incNbrList F) b x m →
        b ∈ incNbrList F a → WordRAM.Std.Path (incNbrList F) a x (m + 1) := by
      intro x m hp hab'
      induction hp with
      | refl => exact .step .refl hab'
      | @step u w m' _ hwu ih' => exact .step ih' hwu
    exact ⟨k + 1, hpre hk ((mem_incNbrList_iff_adj hS).mpr hab)⟩

theorem bfsDist_of_connected {F : Graph} (hS : F.IsSimple)
    (hConn : F.IsConnectedSet {v | v < F.n}) {s : ℕ} (hs : s < F.n)
    {D : List ℕ} (hD : BfsDist F.n (incNbrList F) s D) :
    (∀ v < F.n, D.getD v 0 < F.n) ∧
    D.getD s 0 = 0 ∧
    (∀ v < F.n, D.getD v 0 = 0 → v = s) ∧
    (∀ v < F.n, 0 < D.getD v 0 → ∃ u < F.n, F.adj.Adj v u ∧ D.getD u 0 + 1 = D.getD v 0) := by
  have hlt : ∀ v < F.n, D.getD v 0 < F.n ∧ IsDist (incNbrList F) s v (D.getD v 0) := by
    intro v hv
    rcases hD.2 v hv with ⟨_, hno⟩ | hok
    · obtain ⟨w⟩ := hConn.preconnected ⟨s, hs⟩ ⟨v, hv⟩
      have hw : F.adj.Walk s v := w.map (SimpleGraph.Embedding.induce _).toHom
      obtain ⟨k, hk⟩ := path_of_walk_adj hS hs hw
      exact (hno k hk).elim
    · exact hok
  have hs0 : D.getD s 0 = 0 := by
    have ⟨_, _, hmin⟩ := hlt s hs
    by_contra hne
    exact hmin 0 (by wr_omega) .refl
  have h0eq : ∀ v < F.n, D.getD v 0 = 0 → v = s := by
    intro v hv hd0
    have ⟨_, hpath, _⟩ := hlt v hv
    rw [hd0] at hpath
    cases hpath; rfl
  have hpred : ∀ v < F.n, 0 < D.getD v 0 → ∃ u < F.n, F.adj.Adj v u ∧ D.getD u 0 + 1 = D.getD v 0 := by
    intro v hv hpos
    have ⟨_, hpath, hmin⟩ := hlt v hv
    cases hp : D.getD v 0 with
    | zero => wr_omega
    | succ d' =>
      rw [hp] at hpath hmin
      cases hpath with
      | @step u _ _ hpu huv =>
        have hu_lt : u < F.n := by
          have : ∀ {a b k}, WordRAM.Std.Path (incNbrList F) a b k → a < F.n → b < F.n := by
            intro a b k h; induction h with
            | refl => exact id
            | @step x y _ _ hxy ih =>
              intro ha; have hx := ih ha
              have hadj := (mem_incNbrList_iff_adj hS).mp hxy
              obtain ⟨_, e, he, hJ⟩ := hadj
              have hv' := hS.1 e he
              rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact hv'.2; exact hv'.1
          exact this hpu hs
        have hadj : F.adj.Adj v u := ((mem_incNbrList_iff_adj hS).mp huv).symm
        have ⟨_, hpu_min, hmin_u⟩ := hlt u hu_lt
        have hle : D.getD u 0 ≤ d' := by
          by_contra hgt; exact hmin_u d' (by wr_omega) hpu
        have hge : d' ≤ D.getD u 0 := by
          by_contra hlt'
          exact hmin (D.getD u 0 + 1) (by wr_omega) (.step hpu_min huv)
        exact ⟨u, hu_lt, hadj, by wr_omega⟩
  exact ⟨fun v hv => (hlt v hv).1, hs0, h0eq, hpred⟩

/-! ## Pure functional bucket sort by decreasing distance -/

/-- Key `keyOf n d = (n - 1) - d` reverses distance order so larger distances come first. -/
def keyOf (n d : ℕ) : ℕ := (n - 1) - d

/-- Count vertices `0 .. m - 1` into buckets `1 .. n` (slot `k + 1` counts key `k`). -/
def revBucketCount (D : List ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (n + 1) 0
  | m + 1 =>
    let cnt := revBucketCount D n m
    let k := keyOf n (D.getD m 0)
    cnt.set (k + 1) (cnt.getD (k + 1) 0 + 1)

theorem length_revBucketCount (D : List ℕ) (n m : ℕ) : (revBucketCount D n m).length = n + 1 := by
  induction m with
  | zero => simp [revBucketCount]
  | succ m ih => simp [revBucketCount, ih]

theorem revBucketCount_getD_zero (D : List ℕ) (n m : ℕ) : (revBucketCount D n m).getD 0 0 = 0 := by
  induction m with
  | zero => simp [revBucketCount]
  | succ m ih =>
    simp only [revBucketCount]
    rw [getD_set_ne (by wr_omega)]; exact ih

theorem revBucketCount_getD_succ (D : List ℕ) (n m k : ℕ) (hk : k < n) :
    (revBucketCount D n m).getD (k + 1) 0 =
      ((Finset.range m).filter fun v => keyOf n (D.getD v 0) = k).card := by
  induction m with
  | zero => simp [revBucketCount]
  | succ m ih =>
    simp only [revBucketCount, Finset.range_add_one, Finset.filter_insert]
    by_cases hkm : keyOf n (D.getD m 0) = k
    · rw [hkm, getD_set_self (by rw [length_revBucketCount]; wr_omega), ih,
        ite_eq_left rfl, Finset.card_insert_of_notMem (by simp)]
    · rw [getD_set_ne (by wr_omega), ih, ite_eq_right hkm]

theorem revBucketCount_sum (D : List ℕ) (n m : ℕ) (hD : ∀ v < m, D.getD v 0 < n) :
    (revBucketCount D n m).sum = m := by
  induction m with
  | zero => simp [revBucketCount]
  | succ m ih =>
    simp only [revBucketCount]
    have hlt : keyOf n (D.getD m 0) + 1 < (revBucketCount D n m).length := by
      rw [length_revBucketCount]; simp [keyOf]; have := hD m (by wr_omega); wr_omega
    have hset_sum : ∀ (l : List ℕ) (i : ℕ), i < l.length →
        (l.set i (l.getD i 0 + 1)).sum = l.sum + 1 := by
      intro l; induction l with
      | nil => intro i hi; simp at hi
      | cons a tl ihl =>
        intro i hi; cases i with
        | zero => simp; wr_omega
        | succ i =>
          simp only [List.set_cons_succ, List.sum_cons, List.getD_cons_succ]
          rw [ihl i (by simpa using hi)]; wr_omega
    rw [hset_sum _ _ hlt, ih (fun v hv => hD v (by wr_omega))]

/-- Second pass of counting sort: scatter vertices `0 .. m - 1` into `(cur, ord, pos)`. -/
def revBucketScatter (D : List ℕ) (n : ℕ) : ℕ → List ℕ × List ℕ × List ℕ
  | 0 => (prefixSumList (revBucketCount D n n), List.replicate n 0, List.replicate n 0)
  | m + 1 =>
    let st := revBucketScatter D n m
    let k := keyOf n (D.getD m 0)
    let p := st.1.getD k 0
    (st.1.set k (p + 1), st.2.1.set p m, st.2.2.set m p)

/-- Starting offset of bucket `k` (`0 ≤ k ≤ n`): number of vertices `< n` with key `< k`. -/
def bucketStart (D : List ℕ) (n k : ℕ) : ℕ :=
  ((Finset.range n).filter fun v => keyOf n (D.getD v 0) < k).card

theorem prefixSumList_revBucketCount (D : List ℕ) (n k : ℕ) (hk : k ≤ n) :
    (prefixSumList (revBucketCount D n n)).getD k 0 = bucketStart D n k := by
  have hlen : (revBucketCount D n n).length = n + 1 := length_revBucketCount D n n
  have hplen : (prefixSumList (revBucketCount D n n)).length = n + 1 := by
    rw [length_prefixSumList, hlen]
  rw [List.getD_eq_getElem _ _ (by wr_omega), getElem_prefixSumList]
  induction k with
  | zero =>
    simp only [Nat.zero_add, bucketStart, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
    have h0 : (revBucketCount D n n).take 1 = [(revBucketCount D n n).getD 0 0] := by
      cases hc : revBucketCount D n n with
      | nil => rw [hc] at hlen; simp at hlen
      | cons a tl => simp
    rw [h0, List.sum_singleton, revBucketCount_getD_zero]
  | succ k ih =>
    have htake : (revBucketCount D n n).take (k + 1 + 1) =
        (revBucketCount D n n).take (k + 1) ++ [(revBucketCount D n n).getD (k + 1) 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some,
        List.getD_eq_getElem _ _ (by wr_omega)]
    rw [htake, List.sum_append, List.sum_singleton, ih (by wr_omega),
      revBucketCount_getD_succ D n n k (by wr_omega)]
    unfold bucketStart
    have hunion : ((Finset.range n).filter fun v => keyOf n (D.getD v 0) < k + 1) =
        ((Finset.range n).filter fun v => keyOf n (D.getD v 0) < k) ∪
        ((Finset.range n).filter fun v => keyOf n (D.getD v 0) = k) := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; wr_omega
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2; wr_omega

theorem revBucketScatter_inv (D : List ℕ) (n : ℕ) (hD : ∀ v < n, D.getD v 0 < n) :
    ∀ m ≤ n,
      let st := revBucketScatter D n m
      st.1.length = n + 1 ∧ st.2.1.length = n ∧ st.2.2.length = n ∧
      (∀ k ≤ n, st.1.getD k 0 = bucketStart D n k +
        ((Finset.range m).filter fun v => keyOf n (D.getD v 0) = k).card) ∧
      (∀ v < m,
        let k := keyOf n (D.getD v 0)
        bucketStart D n k ≤ st.2.2.getD v 0 ∧
        st.2.2.getD v 0 < st.1.getD k 0 ∧
        st.2.2.getD v 0 < bucketStart D n (k + 1) ∧
        st.2.1.getD (st.2.2.getD v 0) 0 = v) ∧
      (∀ v₁ < m, ∀ v₂ < m, st.2.2.getD v₁ 0 = st.2.2.getD v₂ 0 → v₁ = v₂) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨by simp only [revBucketScatter, length_prefixSumList, length_revBucketCount],
      by simp only [revBucketScatter, List.length_replicate],
      by simp only [revBucketScatter, List.length_replicate], ?_, fun v hv => by wr_omega, fun v₁ hv₁ => by wr_omega⟩
    intro k hk
    simp only [revBucketScatter, Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    exact prefixSumList_revBucketCount D n k hk
  | succ m ih =>
    obtain ⟨hl1, hl2, hl3, hcur, hpos, hinj⟩ := ih (by wr_omega)
    wr_set st := revBucketScatter D n m
    wr_set km := keyOf n (D.getD m 0)
    have hkm_lt : km < n := by simp only [km, keyOf]; have := hD m (by wr_omega); wr_omega
    wr_set pm := st.1.getD km 0
    have hpm_eq : pm = bucketStart D n km +
        ((Finset.range m).filter fun v => keyOf n (D.getD v 0) = km).card := hcur km (by wr_omega)
    have hcnt_lt : ((Finset.range m).filter fun v => keyOf n (D.getD v 0) = km).card <
        ((Finset.range n).filter fun v => keyOf n (D.getD v 0) = km).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢; exact ⟨by wr_omega, hv.2⟩
      · intro heq
        have hm_in : m ∈ (Finset.range n).filter fun v => keyOf n (D.getD v 0) = km :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), rfl⟩
        rw [← heq] at hm_in; simp at hm_in
    have hbs_succ : bucketStart D n (km + 1) = bucketStart D n km +
        ((Finset.range n).filter fun v => keyOf n (D.getD v 0) = km).card := by
      unfold bucketStart
      have hunion : ((Finset.range n).filter fun v => keyOf n (D.getD v 0) < km + 1) =
          ((Finset.range n).filter fun v => keyOf n (D.getD v 0) < km) ∪
          ((Finset.range n).filter fun v => keyOf n (D.getD v 0) = km) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; wr_omega
      rw [hunion, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; wr_omega
    have hbs_le_n : ∀ k ≤ n, bucketStart D n k ≤ n := fun k _ => by
      unfold bucketStart
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hpm_lt_next : pm < bucketStart D n (km + 1) := by wr_omega
    have hpm_lt_n : pm < n := lt_of_lt_of_le hpm_lt_next (hbs_le_n (km + 1) (by wr_omega))
    have hpm_ne_old : ∀ v < m, st.2.2.getD v 0 ≠ pm := by
      intro v hv heq
      have ⟨hlo, hhi, hnxt, _⟩ := hpos v hv
      wr_set kv := keyOf n (D.getD v 0)
      by_cases hkeq : kv = km
      · rw [hkeq] at hhi; wr_omega
      · have hmono : ∀ a b, a ≤ b → bucketStart D n a ≤ bucketStart D n b := fun a b hab =>
          Finset.card_le_card fun x hx => by simp at hx ⊢; exact ⟨hx.1, by wr_omega⟩
        rcases Nat.lt_or_gt_of_ne hkeq with hlt | hgt
        · have := hmono (kv + 1) km (by wr_omega); wr_omega
        · have := hmono (km + 1) kv (by wr_omega); wr_omega
    have hl1' : (revBucketScatter D n m).1.length = n + 1 := hl1
    have hl2' : (revBucketScatter D n m).2.1.length = n := hl2
    have hl3' : (revBucketScatter D n m).2.2.length = n := hl3
    refine ⟨by simp only [revBucketScatter, List.length_set, hl1'],
      by simp only [revBucketScatter, List.length_set, hl2'],
      by simp only [revBucketScatter, List.length_set, hl3'], ?_, ?_, ?_⟩
    · intro k hk
      simp only [revBucketScatter, Finset.range_add_one, Finset.filter_insert]
      change (st.1.set km (pm + 1)).getD k 0 = _
      by_cases hkk : km = k
      · subst hkk
        rw [getD_set_self (by wr_omega), ite_eq_left rfl, Finset.card_insert_of_notMem (by simp)]
        wr_omega
      · rw [getD_set_ne (by wr_omega), ite_eq_right hkk, hcur k hk]
    · intro v hv
      change let k := keyOf n (D.getD v 0)
        bucketStart D n k ≤ (st.2.2.set m pm).getD v 0 ∧
        (st.2.2.set m pm).getD v 0 < (st.1.set km (pm + 1)).getD k 0 ∧
        (st.2.2.set m pm).getD v 0 < bucketStart D n (k + 1) ∧
        (st.2.1.set pm m).getD ((st.2.2.set m pm).getD v 0) 0 = v
      by_cases hvm : v = m
      · subst v
        dsimp only
        change bucketStart D n km ≤ (st.2.2.set m pm).getD m 0 ∧
          (st.2.2.set m pm).getD m 0 < (st.1.set km (pm + 1)).getD km 0 ∧
          (st.2.2.set m pm).getD m 0 < bucketStart D n (km + 1) ∧
          (st.2.1.set pm m).getD ((st.2.2.set m pm).getD m 0) 0 = m
        rw [getD_set_self (by wr_omega), getD_set_self (by wr_omega), getD_set_self (by wr_omega)]
        exact ⟨by wr_omega, by wr_omega, hpm_lt_next, rfl⟩
      · have hvlt : v < m := by wr_omega
        have ⟨hlo, hhi, hnxt, hord⟩ := hpos v hvlt
        rw [getD_set_ne hvm, getD_set_ne (hpm_ne_old v hvlt)]
        refine ⟨hlo, ?_, hnxt, hord⟩
        by_cases hkk : keyOf n (D.getD v 0) = km
        · rw [hkk, getD_set_self (by wr_omega)]; rw [hkk] at hhi; wr_omega
        · rw [getD_set_ne hkk]; exact hhi
    · intro v₁ hv₁ v₂ hv₂ heq
      change (st.2.2.set m pm).getD v₁ 0 = (st.2.2.set m pm).getD v₂ 0 at heq
      by_cases h1 : v₁ = m <;> by_cases h2 : v₂ = m
      · wr_omega
      · subst h1; rw [getD_set_self (by wr_omega), getD_set_ne h2] at heq
        exact (hpm_ne_old v₂ (by wr_omega) heq.symm).elim
      · subst h2; rw [getD_set_ne h1, getD_set_self (by wr_omega)] at heq
        exact (hpm_ne_old v₁ (by wr_omega) heq).elim
      · rw [getD_set_ne h1, getD_set_ne h2] at heq
        exact hinj v₁ (by wr_omega) v₂ (by wr_omega) heq

/-- Full correctness of `revBucketScatter` + `lastPos` yielding `RevDistOrder`. -/
theorem revDistOrder_of_scatter {F : Graph} (hS : F.IsSimple)
    (hConn : F.IsConnectedSet {v | v < F.n}) (hn2 : 2 ≤ F.n)
    {s : ℕ} (hs : s < F.n) {D lastPos : List ℕ}
    (hD : BfsDist F.n (incNbrList F) s D)
    (hLP_len : lastPos.length = F.n)
    (hLP : ∀ u < F.n,
      lastPos.getD u 0 = ((incNbrList F u).map fun v => (revBucketScatter D F.n F.n).2.2.getD v 0).foldl max 0) :
    RevDistOrder F s (revBucketScatter D F.n F.n).2.1 (revBucketScatter D F.n F.n).2.2 lastPos := by
  obtain ⟨hDlt, hDs0, hD0eq, hDpred⟩ := bfsDist_of_connected hS hConn hs hD
  obtain ⟨hl1, hl2, hl3, hcur, hpos, hinj⟩ := revBucketScatter_inv D F.n hDlt F.n le_rfl
  wr_set ord := (revBucketScatter D F.n F.n).2.1
  wr_set pos := (revBucketScatter D F.n F.n).2.2
  have hbs_le_n : ∀ k ≤ F.n, bucketStart D F.n k ≤ F.n := fun k _ => by
    unfold bucketStart; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hpos_lt : ∀ v < F.n, pos.getD v 0 < F.n := fun v hv => by
    have ⟨_, _, hnxt, _⟩ := hpos v hv
    have hk : keyOf F.n (D.getD v 0) < F.n := by simp [keyOf]; have := hDlt v hv; wr_omega
    exact lt_of_lt_of_le hnxt (hbs_le_n _ (by wr_omega))
  -- `pos` is a bijection on `Fin F.n`, hence surjective!
  have hpos_surj : ∀ i < F.n, ∃ v < F.n, pos.getD v 0 = i := by
    have himg : (Finset.range F.n).image (fun v => pos.getD v 0) = Finset.range F.n := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (hpos_lt v (Finset.mem_range.mp hv))
      · rw [Finset.card_image_of_injOn]
        intro a ha b hb hab
        exact hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hab
    intro i hi
    have hmem : i ∈ (Finset.range F.n).image (fun v => pos.getD v 0) := himg.symm ▸ Finset.mem_range.mpr hi
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
    exact ⟨v, Finset.mem_range.mp hv, heq⟩
  have hord_lt : ∀ i < F.n, ord.getD i 0 < F.n := fun i hi => by
    obtain ⟨v, hv, heq⟩ := hpos_surj i hi
    rw [← heq, (hpos v hv).2.2.2]; exact hv
  have hpos_ord : ∀ i < F.n, pos.getD (ord.getD i 0) 0 = i := fun i hi => by
    obtain ⟨v, hv, heq⟩ := hpos_surj i hi
    rw [← heq, (hpos v hv).2.2.2]
  have hord_pos : ∀ v < F.n, ord.getD (pos.getD v 0) 0 = v := fun v hv => (hpos v hv).2.2.2
  have hmono_D : ∀ u < F.n, ∀ v < F.n, D.getD v 0 < D.getD u 0 → pos.getD u 0 < pos.getD v 0 := by
    intro u hu v hv hlt
    have hku : keyOf F.n (D.getD u 0) < keyOf F.n (D.getD v 0) := by
      simp only [keyOf]; have := hDlt u hu; have := hDlt v hv; wr_omega
    have h1 := (hpos u hu).2.2.1
    have h2 := (hpos v hv).1
    have hmono : bucketStart D F.n (keyOf F.n (D.getD u 0) + 1) ≤ bucketStart D F.n (keyOf F.n (D.getD v 0)) :=
      Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, by wr_omega⟩
    wr_omega
  have hpos_s : pos.getD s 0 = F.n - 1 := by
    have hlt := hpos_lt s hs
    by_contra hne
    obtain ⟨v, hv, hvp⟩ := hpos_surj (F.n - 1) (by wr_omega)
    have hvs : v ≠ s := by intro h; subst h; wr_omega
    have hDv : 0 < D.getD v 0 := by
      by_contra h0; exact hvs (hD0eq v hv (by wr_omega))
    have := hmono_D v hv s hs (by wr_omega)
    wr_omega
  have hlast_eq : 0 < F.n → ord.getD (F.n - 1) 0 = s := fun _ => by
    rw [← hpos_s]; exact hord_pos s hs
  -- Suffix connectivity by induction on `D[v]`
  have hsuff_conn : ∀ t < F.n, F.IsConnectedSet (suffixFinset pos F.n t : Set ℕ) := by
    intro t ht
    have hs_in : s ∈ (suffixFinset pos F.n t : Set ℕ) := by
      simp only [Finset.mem_coe, suffixFinset, Finset.mem_filter, Finset.mem_range, hs, hpos_s, true_and]; wr_omega
    refine { nonempty := ⟨⟨s, hs_in⟩⟩, preconnected := fun a b => ?_ }
    suffices hreach : ∀ k, ∀ v (hv : v ∈ (suffixFinset pos F.n t : Set ℕ)), D.getD v 0 = k →
        (F.adj.induce (suffixFinset pos F.n t : Set ℕ)).Reachable ⟨v, hv⟩ ⟨s, hs_in⟩ by
      exact (hreach (D.getD a.1 0) a.1 a.2 rfl).trans (hreach (D.getD b.1 0) b.1 b.2 rfl).symm
    intro k; induction k with
    | zero =>
      intro v hv h0
      have hvlt : v < F.n := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hvs : v = s := hD0eq v hvlt h0
      subst hvs; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro v hv hk
      have hvlt : v < F.n := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hvt : t ≤ pos.getD v 0 := (Finset.mem_filter.mp hv).2
      obtain ⟨u, hult, hadj, hdu⟩ := hDpred v hvlt (by wr_omega)
      have hupos : pos.getD v 0 < pos.getD u 0 := hmono_D v hvlt u hult (by wr_omega)
      have hu_in : u ∈ (suffixFinset pos F.n t : Set ℕ) := by
        simp only [Finset.mem_coe, suffixFinset, Finset.mem_filter, Finset.mem_range, hult, true_and]; wr_omega
      exact (SimpleGraph.Adj.reachable (show (F.adj.induce _).Adj ⟨v, hv⟩ ⟨u, hu_in⟩ from hadj)).trans
        (ih u hu_in (by wr_omega))
  -- Foldl max helper for `lastPos`
  have hfold_max : ∀ (l : List ℕ) (a : ℕ),
      (∀ x ∈ l, x ≤ l.foldl max a) ∧ a ≤ l.foldl max a ∧
      (∀ M, a ≤ M → (∀ x ∈ l, x ≤ M) → l.foldl max a ≤ M) := by
    intro l; induction l with
    | nil => intro a; exact ⟨fun _ h => by simp at h, le_rfl, fun _ h _ => h⟩
    | cons x tl ih =>
      intro a
      obtain ⟨h1, h2, h3⟩ := ih (max a x)
      refine ⟨fun y hy => ?_, le_trans (le_max_left a x) h2, fun M ha hl => h3 M (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right a y) h2
      · exact h1 y hy
  have hlast_lt : ∀ u < F.n, lastPos.getD u 0 < F.n := fun u hu => by
    rw [hLP u hu]
    have hle := (hfold_max ((incNbrList F u).map fun v => pos.getD v 0) 0).2.2 (F.n - 1)
      (Nat.zero_le _) (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        have hadj := (mem_incNbrList_iff_adj hS).mp hv
        have hvlt : v < F.n := by
          obtain ⟨_, e, he, hJ⟩ := hadj; have := hS.1 e he
          rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact this.2; exact this.1
        have := hpos_lt v hvlt; wr_omega)
    wr_omega
  have hlast_iff : ∀ t < F.n, ∀ u < F.n, pos.getD u 0 < t →
      ((∃ w < F.n, t ≤ pos.getD w 0 ∧ F.adj.Adj u w) ↔ t ≤ lastPos.getD u 0) := by
    intro t ht u hu hut
    rw [hLP u hu]
    constructor
    · rintro ⟨w, _, hwt, hadj⟩
      have hwmem : pos.getD w 0 ∈ (incNbrList F u).map fun v => pos.getD v 0 :=
        List.mem_map.mpr ⟨w, (mem_incNbrList_iff_adj hS).mpr hadj, rfl⟩
      exact le_trans hwt ((hfold_max _ 0).1 _ hwmem)
    · intro htle
      have hpos_t : 0 < t := by wr_omega
      by_contra hno
      push Not at hno
      have hlt_all : ∀ x ∈ (incNbrList F u).map fun v => pos.getD v 0, x ≤ t - 1 := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        have hadj := (mem_incNbrList_iff_adj hS).mp hw
        have hwlt : w < F.n := by
          obtain ⟨_, e, he, hJ⟩ := hadj; have := hS.1 e he
          rcases hJ with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact this.2; exact this.1
        have := hno w hwlt
        have hltw : pos.getD w 0 < t := by
          by_contra hge; exact this (by wr_omega) hadj
        wr_omega
      have hle := (hfold_max _ 0).2.2 (t - 1) (Nat.zero_le _) hlt_all
      wr_omega
  exact ⟨hl2, hl3, hLP_len, hord_lt, hpos_lt, hpos_ord, hord_pos, hlast_eq, hsuff_conn, hlast_lt, hlast_iff⟩

/-! ## Word-RAM procedures -/

/-- Build `(rimAugGraph S.graph S.sites).encode` at `h` from `S.encode` at `a`. -/
wram_def buildRimAug (a, h) {
  n := mem[a]
  m := mem[a + 1]
  m2 := m + m
  omPos := a + 2 + m2
  k := mem[omPos]
  om := omPos + 1
  mem[h] := n + 1
  mem[h + 1] := m + k + k
  dst := h + 2
  for i in 0 .. m2 {
    x := mem[a + 2 + i]
    mem[dst + i] := x
  }
  dst1 := dst + m2
  for i in 0 .. k {
    u := mem[om + i]
    ni := (i + 1) % k
    v := mem[om + ni]
    mem[dst1 + i + i] := u
    mem[dst1 + i + i + 1] := v
  }
  dst2 := dst1 + k + k
  for i in 0 .. k {
    v := mem[om + i]
    mem[dst2 + i + i] := n
    mem[dst2 + i + i + 1] := v
  }
  return dst2 + k + k
}

def buildRimAugSpec (w : ℕ) : Spec (Society × ℕ) where
  pre := fun (S, r) args => ⨆ (a : ℕ) (h : ℕ),
    let F₀ := rimAugGraph S.graph S.sites
    ⌜args = [a, h] ∧ S.IsValid ∧ 0 < S.sites.length ∧
      a + S.encode.length < 2 ^ w ∧ h + F₀.encode.length < 2 ^ w ∧
      F₀.n < 2 ^ w ∧ F₀.m < 2 ^ w⌝ *
    Assn.list a S.encode * Assn.free h (F₀.encode.length + r) *
    $ ((80 * S.graph.m + 180 * S.sites.length + 300 : ℕ) : ℤ)
  post := fun (S, r) args v => ⨆ (a : ℕ) (h : ℕ),
    let F₀ := rimAugGraph S.graph S.sites
    ⌜args = [a, h] ∧ v = h + F₀.encode.length⌝ *
    Assn.list a S.encode * Assn.list h F₀.encode * Assn.free (h + F₀.encode.length) r

private lemma edgeCells_take_succ (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < es.length) :
    edgeCells (es.take (i + 1)) = edgeCells (es.take i) ++ [(es[i]'hi).1, (es[i]'hi).2] := by
  simp only [edgeCells, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem buildRimAug_meets {w : ℕ} {P : Program} {f : ℕ}
    (hp : P.procs[f]? = some buildRimAug) :
    Meets w P f (buildRimAugSpec w) := by
  sep_enter ⟨S, r⟩ with hS hkpos hafit hhfit hnfit hmfit
  wr_set J := S.graph
  wr_set Ω := S.sites
  wr_set F₀ := rimAugGraph J Ω
  -- the augmented vertex count fits in a word
  have hJn1 : J.n + 1 < 2 ^ w := by simpa [F₀, rimAugGraph] using hnfit
  have hFm : F₀.m = J.m + Ω.length + Ω.length := rimAugGraph_m J Ω
  have hFenc : F₀.encode = [J.n + 1, J.m + Ω.length + Ω.length] ++
      edgeCells J.edges ++ edgeCells (flaggedCycleEdges Ω) ++ edgeCells (outerHubEdges J Ω) := by
    simp only [Graph.encode, F₀, rimAugGraph, encPairs, Graph.m, List.length_append,
      flaggedCycleEdges_length, outerHubEdges_length]
    simp [edgeCells, List.append_assoc]
  have hFlen : F₀.encode.length = 2 + (J.m + J.m) + (Ω.length + Ω.length) + (Ω.length + Ω.length) := by
    rw [hFenc]; simp [length_edgeCells, flaggedCycleEdges_length, outerHubEdges_length, Graph.m]; wr_omega
  have hSenc : S.encode = [J.n, J.m] ++ edgeCells J.edges ++ [Ω.length] ++ Ω := by
    simp only [Society.encode, Graph.encode, encPairs, encList, edgeCells, Graph.m,
      List.cons_append, List.nil_append, List.append_assoc, J, Ω]
  have hSsplit : Assn.list a S.encode =
      (a ↦ J.n) * (a + 1 ↦ J.m) * Assn.list (a + 2) (edgeCells J.edges) *
      (a + 2 + (J.m + J.m) ↦ Ω.length) * Assn.list (a + 2 + (J.m + J.m) + 1) Ω := by
    rw [hSenc]
    simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
      List.length_cons, List.length_nil, length_edgeCells, mul_one]
    simp only [← Nat.add_assoc, show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl]
    ac_rfl
  sep_apply hSsplit
  have hFfree : Assn.free h (F₀.encode.length + r) =
      (h ↦ 0) * (h + 1 ↦ 0) *
      Assn.list (h + 2) ((edgeCells J.edges).take 0 ++ List.replicate (J.m + J.m - 0) 0) *
      Assn.list (h + 2 + (J.m + J.m)) (edgeCells ((flaggedCycleEdges Ω).take 0) ++ List.replicate (Ω.length + Ω.length) 0) *
      Assn.list (h + 2 + (J.m + J.m) + Ω.length + Ω.length) (edgeCells ((outerHubEdges J Ω).take 0) ++ List.replicate (Ω.length + Ω.length) 0) *
      Assn.free (h + F₀.encode.length) r := by
    have ha := Assn.free_add' h 1 (1 + ((J.m + J.m) + ((Ω.length + Ω.length) + ((Ω.length + Ω.length) + r))))
    have hb := Assn.free_add' (h + 1) 1 ((J.m + J.m) + ((Ω.length + Ω.length) + ((Ω.length + Ω.length) + r)))
    have hc := Assn.free_add' (h + 1 + 1) (J.m + J.m) ((Ω.length + Ω.length) + ((Ω.length + Ω.length) + r))
    have hd := Assn.free_add' (h + 1 + 1 + (J.m + J.m)) (Ω.length + Ω.length) ((Ω.length + Ω.length) + r)
    have he := Assn.free_add' (h + 1 + 1 + (J.m + J.m) + (Ω.length + Ω.length)) (Ω.length + Ω.length) r
    rw [show F₀.encode.length + r = 1 + (1 + ((J.m + J.m) + ((Ω.length + Ω.length) + ((Ω.length + Ω.length) + r)))) by wr_omega,
      ha, hb, hc, hd, he]
    simp only [Assn.free, List.take_zero, edgeCells, List.flatMap_nil, List.nil_append, Nat.sub_zero,
      List.replicate_one, Assn.list_singleton]
    have e1 : h + 1 + 1 = h + 2 := by wr_omega
    have e2 : h + 2 + (J.m + J.m) + (Ω.length + Ω.length) = h + 2 + (J.m + J.m) + Ω.length + Ω.length := by wr_omega
    have e3 : h + 2 + (J.m + J.m) + Ω.length + Ω.length + (Ω.length + Ω.length) = h + F₀.encode.length := by wr_omega
    rw [e1, e2, e3]; ac_rfl
  sep_apply hFfree
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Loop 1: copy `edgeCells J.edges`
  sep_for (fun i (xv : ℕ) =>
    (⟨[a, h, J.n, J.m, J.m + J.m, a + 2 + (J.m + J.m), Ω.length, a + 2 + (J.m + J.m) + 1,
       h + 2, i, xv, 0, 0, 0, 0, 0],
      i ≤ J.m + J.m,
      20 * (J.m + J.m - i) + 140 * Ω.length + 180,
      [a ↦ J.n, a + 1 ↦ J.m, Assn.list (a + 2) (edgeCells J.edges),
       a + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (a + 2 + (J.m + J.m) + 1) Ω,
       h ↦ J.n + 1, h + 1 ↦ J.m + Ω.length + Ω.length,
       Assn.list (h + 2) ((edgeCells J.edges).take i ++ List.replicate (J.m + J.m - i) 0),
       Assn.list (h + 2 + (J.m + J.m)) (edgeCells ((flaggedCycleEdges Ω).take 0) ++ List.replicate (Ω.length + Ω.length) 0),
       Assn.list (h + 2 + (J.m + J.m) + Ω.length + Ω.length) (edgeCells ((outerHubEdges J Ω).take 0) ++ List.replicate (Ω.length + Ω.length) 0),
       Assn.free (h + F₀.encode.length) r]⟩ : SInv))
    with xv
  · have hlen_ec : (edgeCells J.edges).length = J.m + J.m := length_edgeCells J.edges
    have hlen_buf : ((edgeCells J.edges).take i ++ List.replicate (J.m + J.m - i) 0).length = J.m + J.m := by
      simp [hlen_ec]; wr_omega
    sep_step; sep_step
    apply List.ext_getElem (by simp [hlen_ec]; wr_omega)
    intro idx h1 h2
    rw [List.getElem_set]
    by_cases hij : i = idx
    · subst hij
      rw [ite_eq_left rfl, List.getElem_append_left (by simp [hlen_ec]; wr_omega)]
      simp [hx]
    · rw [ite_eq_right hij]
      rcases Nat.lt_or_gt_of_ne (Ne.symm hij) with hlt | hgt
      · rw [List.getElem_append_left (by simp [hlen_ec]; wr_omega),
            List.getElem_append_left (by simp [hlen_ec]; wr_omega)]; simp
      · rw [List.getElem_append_right (by simp [hlen_ec]; wr_omega),
            List.getElem_append_right (by simp [hlen_ec]; wr_omega)]; simp
  · sep_step
    -- Loop 2: write `edgeCells (flaggedCycleEdges Ω)`
    sep_for (fun i (tmp : ℕ × ℕ × ℕ) =>
      (⟨[a, h, J.n, J.m, J.m + J.m, a + 2 + (J.m + J.m), Ω.length, a + 2 + (J.m + J.m) + 1,
         h + 2, i, xv, h + 2 + (J.m + J.m), tmp.1, tmp.2.1, tmp.2.2, 0],
        i ≤ Ω.length,
        55 * (Ω.length - i) + 55 * Ω.length + 120,
        [a ↦ J.n, a + 1 ↦ J.m, Assn.list (a + 2) (edgeCells J.edges),
         a + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (a + 2 + (J.m + J.m) + 1) Ω,
         h ↦ J.n + 1, h + 1 ↦ J.m + Ω.length + Ω.length,
         Assn.list (h + 2) ((edgeCells J.edges).take (J.m + J.m) ++ List.replicate (J.m + J.m - (J.m + J.m)) 0),
         Assn.list (h + 2 + (J.m + J.m))
           (edgeCells ((flaggedCycleEdges Ω).take i) ++ List.replicate ((Ω.length - i) + (Ω.length - i)) 0),
         Assn.list (h + 2 + (J.m + J.m) + Ω.length + Ω.length) (edgeCells ((outerHubEdges J Ω).take 0) ++ List.replicate (Ω.length + Ω.length) 0),
         Assn.free (h + F₀.encode.length) r]⟩ : SInv)) with ⟨uv, niv, vv⟩
    · have hni : (i + 1) % Ω.length < Ω.length := Nat.mod_lt _ hkpos
      have hlen_b2 : (edgeCells ((flaggedCycleEdges Ω).take i) ++ List.replicate ((Ω.length - i) + (Ω.length - i)) 0).length =
          Ω.length + Ω.length := by simp [length_edgeCells]; wr_omega
      have hlen_p2 : (edgeCells ((flaggedCycleEdges Ω).take i)).length = i + i := by
        simp [length_edgeCells]; wr_omega
      sep_step; sep_step; sep_step; sep_step; sep_step
      have hfl : i < (flaggedCycleEdges Ω).length := by simp [hhi]
      rw [edgeCells_take_succ _ hfl]
      apply List.ext_getElem (by simp [length_edgeCells]; wr_omega)
      intro idx h1 h2
      rw [List.getElem_set, List.getElem_set]
      by_cases h1eq : i + i + 1 = idx
      · subst h1eq
        rw [ite_eq_left rfl,
          List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlen_p2]; wr_omega),
          List.getElem_append_right (by rw [hlen_p2]; exact Nat.le_succ _)]
        have hsub : i + i + 1 - (edgeCells ((flaggedCycleEdges Ω).take i)).length = 1 := by wr_omega
        simp only [hsub]
        simp [flaggedCycleEdges, *]
      · rw [ite_eq_right h1eq]
        by_cases h0eq : i + i = idx
        · subst h0eq
          rw [ite_eq_left rfl,
            List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlen_p2]; wr_omega),
            List.getElem_append_right (by rw [hlen_p2])]
          have hsub : i + i - (edgeCells ((flaggedCycleEdges Ω).take i)).length = 0 := by wr_omega
          simp only [hsub]
          simp [flaggedCycleEdges, *]
        · rw [ite_eq_right h0eq]
          rcases Nat.lt_or_gt_of_ne (Ne.symm h0eq) with hlt | hgt
          · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by simp [hlen_p2]; wr_omega),
                List.getElem_append_left (by wr_omega)]
          · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by simp [hlen_p2]; wr_omega)]
            simp
    · sep_step
      -- Loop 3: write `edgeCells (outerHubEdges J Ω)`
      sep_for (fun i (vv2 : ℕ) =>
        (⟨[a, h, J.n, J.m, J.m + J.m, a + 2 + (J.m + J.m), Ω.length, a + 2 + (J.m + J.m) + 1,
           h + 2, i, xv, h + 2 + (J.m + J.m), uv, niv, vv2,
           h + 2 + (J.m + J.m) + Ω.length + Ω.length],
          i ≤ Ω.length,
          40 * (Ω.length - i) + 50,
          [a ↦ J.n, a + 1 ↦ J.m, Assn.list (a + 2) (edgeCells J.edges),
           a + 2 + (J.m + J.m) ↦ Ω.length, Assn.list (a + 2 + (J.m + J.m) + 1) Ω,
           h ↦ J.n + 1, h + 1 ↦ J.m + Ω.length + Ω.length,
           Assn.list (h + 2) ((edgeCells J.edges).take (J.m + J.m) ++ List.replicate (J.m + J.m - (J.m + J.m)) 0),
           Assn.list (h + 2 + (J.m + J.m))
             (edgeCells ((flaggedCycleEdges Ω).take Ω.length) ++ List.replicate ((Ω.length - Ω.length) + (Ω.length - Ω.length)) 0),
           Assn.list (h + 2 + (J.m + J.m) + Ω.length + Ω.length)
             (edgeCells ((outerHubEdges J Ω).take i) ++ List.replicate ((Ω.length - i) + (Ω.length - i)) 0),
           Assn.free (h + F₀.encode.length) r]⟩ : SInv)) with vv2
      · have hlen_b3 : (edgeCells ((outerHubEdges J Ω).take i) ++ List.replicate ((Ω.length - i) + (Ω.length - i)) 0).length =
            Ω.length + Ω.length := by simp [length_edgeCells]; wr_omega
        have hlen_p3 : (edgeCells ((outerHubEdges J Ω).take i)).length = i + i := by
          simp [length_edgeCells]; wr_omega
        sep_step; sep_step; sep_step
        have hol : i < (outerHubEdges J Ω).length := by simp [hhi]
        rw [edgeCells_take_succ _ hol]
        apply List.ext_getElem (by simp [length_edgeCells]; wr_omega)
        intro idx h1 h2
        rw [List.getElem_set, List.getElem_set]
        by_cases h1eq : i + i + 1 = idx
        · subst h1eq
          rw [ite_eq_left rfl,
            List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlen_p3]; wr_omega),
            List.getElem_append_right (by rw [hlen_p3]; exact Nat.le_succ _)]
          have hsub : i + i + 1 - (edgeCells ((outerHubEdges J Ω).take i)).length = 1 := by wr_omega
          simp only [hsub]
          simp [outerHubEdges]
        · rw [ite_eq_right h1eq]
          by_cases h0eq : i + i = idx
          · subst h0eq
            rw [ite_eq_left rfl,
              List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlen_p3]; wr_omega),
              List.getElem_append_right (by rw [hlen_p3])]
            have hsub : i + i - (edgeCells ((outerHubEdges J Ω).take i)).length = 0 := by wr_omega
            simp only [hsub]
            simp [outerHubEdges]
          · rw [ite_eq_right h0eq]
            rcases Nat.lt_or_gt_of_ne (Ne.symm h0eq) with hlt | hgt
            · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by simp [hlen_p3]; wr_omega),
                  List.getElem_append_left (by wr_omega)]
            · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by simp [hlen_p3]; wr_omega)]
              simp
      · have hmergeF : (h ↦ J.n + 1) * (h + 1 ↦ J.m + Ω.length + Ω.length) *
            Assn.list (h + 2) ((edgeCells J.edges).take (J.m + J.m) ++ List.replicate (J.m + J.m - (J.m + J.m)) 0) *
            Assn.list (h + 2 + (J.m + J.m))
              (edgeCells ((flaggedCycleEdges Ω).take Ω.length) ++ List.replicate ((Ω.length - Ω.length) + (Ω.length - Ω.length)) 0) *
            Assn.list (h + 2 + (J.m + J.m) + Ω.length + Ω.length)
              (edgeCells ((outerHubEdges J Ω).take Ω.length) ++ List.replicate ((Ω.length - Ω.length) + (Ω.length - Ω.length)) 0) =
            Assn.list h F₀.encode := by
          simp only [Nat.sub_self, Nat.add_zero, List.replicate_zero, List.append_nil]
          rw [List.take_of_length_le (by rw [length_edgeCells]; exact le_rfl),
            List.take_of_length_le (by simp), List.take_of_length_le (by simp), hFenc]
          simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
            List.length_cons, List.length_nil, length_edgeCells, flaggedCycleEdges_length,
            Graph.m, mul_one, ← Nat.add_assoc, show (0 : ℕ) + 1 = 1 by rfl,
            show (1 : ℕ) + 1 = 2 by rfl]
        sep_apply hmergeF
        sep_apply hSsplit.symm
        have hret : h + 2 + (J.m + J.m) + Ω.length + Ω.length + Ω.length + Ω.length =
            h + F₀.encode.length := by wr_omega
        sep_run

/-- Counting-sort vertices `0 .. n - 1` by decreasing distance in `D`, producing `ord` at
`h + n + 1` and `pos` at `h + 2 * n + 1` (with scratch `cnt` at `h` of length `n + 1`). -/
wram_def revDistOrder (prefP : ℕ) (dAddr, n, h) {
  nm1 := n - 1
  for v in 0 .. n {
    dv := mem[dAddr + v]
    k := nm1 - dv
    c := mem[h + k + 1]
    mem[h + k + 1] := c + 1
  }
  z := prefP(h, n + 1)
  ord := h + n + 1
  pos := ord + n
  for v in 0 .. n {
    dv := mem[dAddr + v]
    k := nm1 - dv
    p := mem[h + k]
    mem[h + k] := p + 1
    mem[ord + p] := v
    mem[pos + v] := p
  }
  return pos + n
}

def revDistOrderSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (D, n, r) args => ⨆ (dAddr : ℕ) (h : ℕ),
    ⌜args = [dAddr, n, h] ∧ D.length = n ∧ 0 < n ∧ (∀ v < n, D.getD v 0 < n) ∧
      h + n + 1 + n + n < 2 ^ w⌝ *
    Assn.list dAddr D * Assn.free h (n + 1 + n + n + r) * $ ((160 * n + 200 : ℕ) : ℤ)
  post := fun (D, n, r) args v => ⨆ (dAddr : ℕ) (h : ℕ),
    ⌜args = [dAddr, n, h] ∧ v = h + n + 1 + n + n⌝ *
    Assn.list dAddr D *
    Assn.block h (n + 1) *
    Assn.list (h + n + 1) (revBucketScatter D n n).2.1 *
    Assn.list (h + n + 1 + n) (revBucketScatter D n n).2.2 *
    Assn.free (h + n + 1 + n + n) r

theorem revDistOrder_meets {w : ℕ} {P : Program} {f prefP : ℕ}
    (hp : P.procs[f]? = some (revDistOrder prefP))
    (hPref : Meets w P prefP ((prefixSumsSpec w).withCost fun xs _ => 22 * xs.length + 15)) :
    Meets w P f (revDistOrderSpec w) := by
  sep_enter ⟨D, n, r⟩ with hDlen hn0 hDlt hfit
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsp0 : Assn.free h (n + 1 + n + n + r) =
      Assn.list h (revBucketCount D n 0) *
      Assn.list (h + n + 1) (List.replicate n 0) *
      Assn.list (h + n + 1 + n) (List.replicate n 0) *
      Assn.free (h + n + 1 + n + n) r := by
    have h1 := Assn.free_add' h (n + 1) (n + (n + r))
    have h2 := Assn.free_add' (h + (n + 1)) n (n + r)
    have h3 := Assn.free_add' (h + (n + 1) + n) n r
    rw [show n + 1 + n + n + r = (n + 1) + (n + (n + r)) by wr_omega, h1, h2, h3]
    simp only [Assn.free, revBucketCount]
    have ha1 : h + (n + 1) = h + n + 1 := by wr_omega
    rw [ha1]; ac_rfl
  sep_apply hsp0
  sep_step
  -- Pass 1: count bucket sizes
  sep_for (fun v (tmp : ℕ × ℕ × ℕ) =>
    (⟨[dAddr, n, h, n - 1, v, tmp.1, tmp.2.1, tmp.2.2, 0, 0, 0, 0], v ≤ n,
      40 * (n - v) + 100 * n + 160,
      [Assn.list dAddr D, Assn.list h (revBucketCount D n v),
       Assn.list (h + n + 1) (List.replicate n 0),
       Assn.list (h + n + 1 + n) (List.replicate n 0),
       Assn.free (h + n + 1 + n + n) r]⟩ : SInv)) with ⟨dv0, k0, c0⟩
  · have hlen_c := length_revBucketCount D n v
    have hDv : D.getD v 0 < n := hDlt v hhi
    have hklt : keyOf n (D.getD v 0) + 1 < n + 1 := by simp [keyOf]; wr_omega
    have hc_le : (revBucketCount D n v).getD (keyOf n (D.getD v 0) + 1) 0 ≤ v := by
      rw [revBucketCount_getD_succ D n v (keyOf n (D.getD v 0)) (by wr_omega)]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    sep_step; sep_step; sep_step
    have hget : D[v]'(by wr_omega) = D.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hidx_lt : n - 1 - D[v]'(by wr_omega) + 1 < (revBucketCount D n v).length := by
      rw [hlen_c]; rw [← hget] at hklt; simp only [keyOf] at hklt; wr_omega
    have hc_lt : c < n := by
      have : c = (revBucketCount D n v).getD (keyOf n (D.getD v 0) + 1) 0 := by
        rw [hc, ← List.getD_eq_getElem _ 0, hk, hget]; rfl
      wr_omega
    sep_step
    have hset : (revBucketCount D n v).set (n - 1 - D[v]'(by wr_omega) + 1)
        ((revBucketCount D n v)[n - 1 - D[v]'(by wr_omega) + 1]'hidx_lt + 1) =
        revBucketCount D n (v + 1) := by
      simp only [revBucketCount, keyOf, ← hget]
      rw [List.getD_eq_getElem _ _ hidx_lt]
    subst hc; subst hk
    exact hset
  · -- Prefix sums on `cnt`
    have hsum : (revBucketCount D n n).sum = n := revBucketCount_sum D n n hDlt
    have hclen : (revBucketCount D n n).length = n + 1 := length_revBucketCount D n n
    sep_step from (revBucketCount D n n)
    sep_step; sep_step
    -- Pass 2: scatter into `ord` and `pos`
    sep_for (fun v (tmp : ℕ × ℕ × ℕ) =>
      (⟨[dAddr, n, h, n - 1, v, tmp.1, tmp.2.1, c0, 0, h + n + 1, h + n + 1 + n, tmp.2.2], v ≤ n,
        55 * (n - v) + 40,
        [Assn.list dAddr D,
         Assn.list h (revBucketScatter D n v).1,
         Assn.list (h + n + 1) (revBucketScatter D n v).2.1,
         Assn.list (h + n + 1 + n) (revBucketScatter D n v).2.2,
         Assn.free (h + n + 1 + n + n) r]⟩ : SInv)) with ⟨dv1, k1, p1⟩
    · obtain ⟨hl1, hl2, hl3, hcur, _, _⟩ := revBucketScatter_inv D n hDlt v (by wr_omega)
      have hDv : D.getD v 0 < n := hDlt v hhi
      have hklt : keyOf n (D.getD v 0) < n := by simp [keyOf]; wr_omega
      have hp_lt : (revBucketScatter D n v).1.getD (keyOf n (D.getD v 0)) 0 < n := by
        rw [hcur _ (by wr_omega)]
        have hlt_c : ((Finset.range v).filter fun x => keyOf n (D.getD x 0) = keyOf n (D.getD v 0)).card <
            ((Finset.range n).filter fun x => keyOf n (D.getD x 0) = keyOf n (D.getD v 0)).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => by
            simp at hx ⊢; exact ⟨by wr_omega, hx.2⟩, fun heq => ?_⟩)
          have hmem : v ∈ (Finset.range n).filter fun x => keyOf n (D.getD x 0) = keyOf n (D.getD v 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, rfl⟩
          rw [← heq] at hmem; simp at hmem
        have hle_tot : bucketStart D n (keyOf n (D.getD v 0)) +
            ((Finset.range n).filter fun x => keyOf n (D.getD x 0) = keyOf n (D.getD v 0)).card ≤ n := by
          unfold bucketStart
          rw [← Finset.card_union_of_disjoint]
          · exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (by simp)
          · rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; wr_omega
        wr_omega
      sep_step; sep_step; sep_step
      have hget : D[v]'(by wr_omega) = D.getD v 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hk_eq : k = keyOf n (D.getD v 0) := by rw [hk, ← hget]; rfl
      have hp_lt' : p < n := by
        rw [hp_1, ← List.getD_eq_getElem, hk_eq]; exact hp_lt
      have hidx_lt : n - 1 - D[v]'(by wr_omega) < (revBucketScatter D n v).1.length := by
        rw [hl1]; rw [← hget] at hklt; simp only [keyOf] at hklt; wr_omega
      have hstep_eq :
          (revBucketScatter D n v).1.set (n - 1 - D[v]'(by wr_omega))
            ((revBucketScatter D n v).1[n - 1 - D[v]'(by wr_omega)]'hidx_lt + 1) =
            (revBucketScatter D n (v + 1)).1 ∧
          (revBucketScatter D n v).2.1.set
            ((revBucketScatter D n v).1[n - 1 - D[v]'(by wr_omega)]'hidx_lt) v =
            (revBucketScatter D n (v + 1)).2.1 ∧
          (revBucketScatter D n v).2.2.set v
            ((revBucketScatter D n v).1[n - 1 - D[v]'(by wr_omega)]'hidx_lt) =
            (revBucketScatter D n (v + 1)).2.2 := by
        refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [revBucketScatter, keyOf, ← hget]; rw [List.getD_eq_getElem _ _ hidx_lt])
      sep_step; sep_step; sep_step
      · subst hp_1; subst hk; exact hstep_eq.1
      · subst hp_1; subst hk; exact hstep_eq.2.1
      · subst hp_1; subst hk; exact hstep_eq.2.2
    · obtain ⟨hl1, _, _, _, _, _⟩ := revBucketScatter_inv D n hDlt n le_rfl
      sep_apply Assn.list_le_block (a := h) hl1
      sep_run

/-- Compute `lastPos[u] = max { pos[v] | v ∈ G u }` at `h` (`n` cells) from CSR `o, nb`. -/
wram_def computeLastPos (o, nb, pos, n, h) {
  for u in 0 .. n {
    lo := mem[o + u]
    hi := mem[o + u + 1]
    mx := 0
    for idx in lo .. hi {
      v := mem[nb + idx]
      pv := mem[pos + v]
      if mx < pv {
        mx := pv
      }
    }
    mem[h + u] := mx
  }
  return h + n
}

/-- Pure specification of `lastPos` computed by `computeLastPos`. -/
def lastPosList (G : ℕ → List ℕ) (P : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map fun u => ((G u).map fun v => P.getD v 0).foldl max 0

theorem lastPosList_length (G : ℕ → List ℕ) (P : List ℕ) (n : ℕ) :
    (lastPosList G P n).length = n := by simp [lastPosList]

theorem lastPosList_getD {G : ℕ → List ℕ} {P : List ℕ} {n u : ℕ} (hu : u < n) :
    (lastPosList G P n).getD u 0 = ((G u).map fun v => P.getD v 0).foldl max 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [lastPosList, hu])]
  simp [lastPosList]

def computeLastPosSpec (w : ℕ) : Spec ((ℕ → List ℕ) × List ℕ × ℕ × ℕ) where
  pre := fun (G, P, n, r) args => ⨆ (o : ℕ) (nb : ℕ) (pos : ℕ) (h : ℕ),
    ⌜args = [o, nb, pos, n, h] ∧ P.length = n ∧
      (∀ u < n, ∀ v ∈ G u, v < n) ∧ h + n < 2 ^ w ∧ start G n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj o nb n G * Assn.list pos P * Assn.free h (n + r) *
    $ ((50 * n + 45 * start G n + 100 : ℕ) : ℤ)
  post := fun (G, P, n, r) args v => ⨆ (o : ℕ) (nb : ℕ) (pos : ℕ) (h : ℕ),
    ⌜args = [o, nb, pos, n, h] ∧ v = h + n⌝ *
    Assn.adj o nb n G * Assn.list pos P * Assn.list h (lastPosList G P n) * Assn.free (h + n) r

theorem computeLastPos_meets {w : ℕ} {P_prog : Program} {f : ℕ}
    (hp : P_prog.procs[f]? = some computeLastPos) :
    Meets w P_prog f (computeLastPosSpec w) := by
  sep_enter ⟨G, P, n, r⟩ with hPlen hGlt hfit hstfit hw1
  have hinit : Assn.free h (n + r) =
      Assn.list h ((lastPosList G P n).take 0 ++ List.replicate (n - 0) 0) * Assn.free (h + n) r := by
    rw [Assn.free_add']; simp [Assn.free]
  sep_apply hinit
  sep_for (fun u (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[o, nb, pos, n, h, u, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2],
      u ≤ n,
      40 * (n - u) + 45 * (start G n - start G u) + 40,
      [Assn.adj o nb n G, Assn.list pos P,
       Assn.list h ((lastPosList G P n).take u ++ List.replicate (n - u) 0),
       Assn.free (h + n) r]⟩ : SInv)) with ⟨lov, hiv, mxv, idxv, vv, pvv⟩
  · sep_apply (adj_eq o nb n G).symm
    have hoff_len : (offsets n G).length = n + 1 := length_offsets n G
    have htar_len : (targets n G).length = start G n := length_targets n G
    have hlo_eq : (offsets n G)[u]'(by rw [hoff_len]; wr_omega) = start G u := by simp [offsets]
    have hhi_eq : (offsets n G)[u + 1]'(by rw [hoff_len]; wr_omega) = start G (u + 1) := by simp [offsets]
    have hst_succ : start G (u + 1) = start G u + (G u).length := start_succ G u
    have hst_le : start G (u + 1) ≤ start G n := start_mono G (by wr_omega)
    sep_step; sep_step; sep_step
    rw [hlo_eq] at hlo_1; rw [hhi_eq] at hhi_1; subst hlo_1; subst hhi_1
    sep_for (fun idx (tmp2 : ℕ × ℕ) =>
      (⟨[o, nb, pos, n, h, u, start G u, start G (u + 1),
         (((G u).take (idx - start G u)).map fun v => P.getD v 0).foldl max 0,
         idx, tmp2.1, tmp2.2],
        start G u ≤ idx ∧ idx ≤ start G (u + 1),
        35 * (start G (u + 1) - idx) + 40 * (n - (u + 1)) + 45 * (start G n - start G (u + 1)) + 50,
        [Assn.list o (offsets n G), Assn.list nb (targets n G), Assn.list pos P,
         Assn.list h ((lastPosList G P n).take u ++ List.replicate (n - u) 0),
         Assn.free (h + n) r]⟩ : SInv)) with ⟨v0, pv0⟩
    · have hk_lt : idx - start G u < (G u).length := by wr_omega
      have hnb_eq : (targets n G)[idx]'(by rw [htar_len]; wr_omega) = (G u)[idx - start G u]'hk_lt := by
        have h1 := targets_getD (n := n) (G := G) (u := u) (r := idx - start G u) hhi hk_lt
        rw [Nat.add_sub_cancel' hinv_1, List.getD_eq_getElem _ _ (by rw [htar_len]; wr_omega),
          List.getD_eq_getElem _ _ hk_lt] at h1
        exact h1
      have hvlt : (G u)[idx - start G u]'hk_lt < n := hGlt u hhi _ (List.getElem_mem hk_lt)
      sep_step
      rw [hnb_eq] at hv; subst hv
      sep_step
      have hfold_step :
          max ((((G u).take (idx - start G u)).map fun v => P.getD v 0).foldl max 0)
            (P[(G u)[idx - start G u]'hk_lt]'(by wr_omega)) =
          (((G u).take (idx + 1 - start G u)).map fun v => P.getD v 0).foldl max 0 := by
        rw [show idx + 1 - start G u = (idx - start G u) + 1 by wr_omega,
          List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step
      · have hmax : pv =
            max ((((G u).take (idx - start G u)).map fun v => P.getD v 0).foldl max 0)
              (P[(G u)[idx - start G u]'hk_lt]'(by wr_omega)) := by
          rw [hpv]; exact (max_eq_right (by wr_omega)).symm
        rw [hmax, hfold_step]; sep_run
      · have hmax : ((((G u).take (idx - start G u)).map fun v => P.getD v 0).foldl max 0) =
            max ((((G u).take (idx - start G u)).map fun v => P.getD v 0).foldl max 0)
              (P[(G u)[idx - start G u]'hk_lt]'(by wr_omega)) := by
          rw [← hpv]; exact (max_eq_left (by wr_omega)).symm
        rw [hmax, hfold_step]; sep_run
    · have hlen_buf : ((lastPosList G P n).take u ++ List.replicate (n - u) 0).length = n := by
        simp [lastPosList_length]; wr_omega
      have htake_full : (G u).take (start G (u + 1) - start G u) = G u := by
        rw [hst_succ, Nat.add_sub_cancel_left]; exact List.take_length
      sep_apply adj_eq o nb n G
      sep_step
      rw [htake_full]
      have hset_eq : ((lastPosList G P n).take u ++ List.replicate (n - u) 0).set u
          (((G u).map fun v => P.getD v 0).foldl max 0) =
          (lastPosList G P n).take (u + 1) ++ List.replicate (n - (u + 1)) 0 := by
        apply List.ext_getElem (by simp [lastPosList_length]; wr_omega)
        intro i hi1 hi2
        rw [List.getElem_set]
        by_cases hiu : i = u
        · subst hiu
          rw [ite_eq_left rfl, List.getElem_append_left (by simp [lastPosList_length]; wr_omega)]
          simp [lastPosList]
        · rw [ite_eq_right (Ne.symm hiu)]
          rcases Nat.lt_or_gt_of_ne hiu with hlt | hgt
          · rw [List.getElem_append_left (by simp [lastPosList_length]; wr_omega),
                List.getElem_append_left (by simp [lastPosList_length]; wr_omega)]
            simp
          · rw [List.getElem_append_right (by simp [lastPosList_length]; wr_omega),
                List.getElem_append_right (by simp [lastPosList_length]; wr_omega)]
            simp
      exact hset_eq
  · rw [List.take_of_length_le (by rw [lastPosList_length])]
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run

/-- Linkable deterministic module for Theorem 9.1 preprocessing (needs `prefixSums` from
`WordRAM.Std.arrayMod`). -/
def sweepPrepMod : Module String :=
  ⟨[("buildRimAug", fun _ => buildRimAug),
    ("revDistOrder", fun idx => revDistOrder (idx "prefixSums")),
    ("computeLastPos", fun _ => computeLastPos)]⟩

theorem sweepPrepMod_noRand : sweepPrepMod.NoRand := by
  unfold sweepPrepMod; wram_no_rand

theorem sweepPrepMod_meets {w : ℕ} {P : Program} {idx : String → ℕ}
    (hP : sweepPrepMod.Placed P idx) (hArr : arrayMod.Placed P idx) :
    Meets w P (idx "buildRimAug") (buildRimAugSpec w) ∧
    Meets w P (idx "revDistOrder") (revDistOrderSpec w) ∧
    Meets w P (idx "computeLastPos") (computeLastPosSpec w) := by
  have hPref := prefixSums_meets (w := w) (hArr.get (n := "prefixSums") (b := fun _ => prefixSums)
    (by first | mem_step | simp [arrayMod]))
  exact ⟨buildRimAug_meets (hP.get (n := "buildRimAug") (b := fun _ => buildRimAug) (by first | mem_step | simp [sweepPrepMod])),
    revDistOrder_meets (hP.get (n := "revDistOrder") (b := fun idx => revDistOrder (idx "prefixSums"))
      (by first | mem_step | simp [sweepPrepMod])) hPref,
    computeLastPos_meets (hP.get (n := "computeLastPos") (b := fun _ => computeLastPos) (by first | mem_step | simp [sweepPrepMod]))⟩

end MinorDecomp
