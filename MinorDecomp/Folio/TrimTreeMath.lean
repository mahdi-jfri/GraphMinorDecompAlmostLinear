module

public import MinorDecomp.Folio.Contract
public import MinorDecomp.Folio.RowIsoHelpers
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Graph and Local-CSR Lemmas for `trimBranchTreeProg`

Pure mathematical lemmas supporting `MinorDecomp/Folio/TrimTreeAlgo.lean`:
- `trim_isAcyclic_add_pendant` and `branchTreeGraph_isTree_of_reach_acyclic` for BFS spanning-tree
  acyclicity and connectivity.
- `vIdxPrefix`, `vIdxClearPrefix`, `localDeg`, `localDegList`, and `localOff` for the linear-time
  local-CSR builder.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Pure graph-theoretic lemmas for BFS spanning-tree acyclicity and connectivity -/

/-- Adding an edge `{a, b}` where `b` is isolated in `H` preserves `SimpleGraph.IsAcyclic`. -/
theorem trim_isAcyclic_add_pendant {V : Type*} [DecidableEq V] {H H' : SimpleGraph V}
    (hH : H.IsAcyclic) {a b : V} (hab : a ≠ b)
    (hisol : ∀ z, ¬ H.Adj b z)
    (hH' : ∀ u v, H'.Adj u v ↔ H.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    H'.IsAcyclic := by
  intro v p hp
  have hnb : ∀ z, H'.Adj b z → z = a := by
    intro z hbz
    rcases (hH' b z).mp hbz with h | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h (hisol z)
    · exact absurd h1.symm hab
    · exact h2
  by_cases hb : b ∈ p.support
  · let p' := p.rotate b hb
    have hp' : p'.IsCycle := hp.rotate hb
    have hlen3 : 3 ≤ p'.length := hp'.three_le_length
    cases h1 : p' with
    | nil => rw [h1] at hlen3; simp at hlen3
    | cons hbx q =>
      rename_i x
      have hx : x = a := hnb x hbx
      subst x
      have hq_pos : 0 < q.length := by
        rw [h1, SimpleGraph.Walk.length_cons] at hlen3; wr_omega
      have hlast_in : s(a, b) ∈ q.edges := by
        have hrev : ∀ {u w : V} (r : H'.Walk u w), 0 < r.length →
            ∃ z, H'.Adj z w ∧ s(z, w) ∈ r.edges := by
          intro u w r; induction r with
          | nil => intro h; simp at h
          | cons huv r' ih =>
            rename_i u0 v0 w0
            intro _
            cases r' with
            | nil => exact ⟨u0, huv, by simp⟩
            | cons hvw r'' =>
              obtain ⟨z, hzw, hmem⟩ := ih (by simp)
              exact ⟨z, hzw, List.mem_cons_of_mem _ hmem⟩
        obtain ⟨z, hzb, hmem⟩ := hrev q hq_pos
        have hza : z = a := hnb z hzb.symm
        rwa [hza] at hmem
      have hnd := hp'.edges_nodup
      rw [h1, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 (by rwa [Sym2.eq_swap])
  · have hlift : ∀ {u w : V} (q : H'.Walk u w), b ∉ q.support →
        ∃ q0 : H.Walk u w, q0.edges = q.edges ∧ q0.support = q.support := by
      intro u w q; induction q with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | cons huv q' ih =>
        rename_i u0 v0 w0
        intro hnot
        have hu0 : b ≠ u0 := fun h => hnot (by simp [h])
        have hv0 : b ≠ v0 := fun h => hnot (by simp [h])
        have huvH : H.Adj u0 v0 := by
          rcases (hH' u0 v0).mp huv with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h
          · exact absurd h2.symm hv0
          · exact absurd h1.symm hu0
        have hnot' : b ∉ q'.support := fun h => hnot (by simp [h])
        obtain ⟨q0, he, hs⟩ := ih hnot'
        exact ⟨SimpleGraph.Walk.cons huvH q0, by simp [he], by simp [hs]⟩
    obtain ⟨p0, he, hs⟩ := hlift p hb
    have hp0_cyc : p0.IsCycle := by
      refine ⟨⟨⟨by rw [he]; exact hp.edges_nodup⟩, ?_⟩, ?_⟩
      · intro hnil; exact hp.ne_nil (by
          have : p0.edges = [] := by rw [hnil]; rfl
          rw [this] at he
          cases p with | nil => rfl | cons _ _ => simp at he)
      · have ht : p0.support.tail = p.support.tail := congrArg List.tail hs
        rw [ht]; exact hp.support_nodup
    exact hH p0 hp0_cyc

/-- If `B` is nonempty, `B[0]` reaches every `B[k]` in `(branchTreeGraph G T).induce B.toFinset`,
and that induced graph is acyclic, then it is a tree. -/
theorem branchTreeGraph_isTree_of_reach_acyclic {G : Graph} {B T : List ℕ}
    (hB_ne : 0 < B.length)
    (hreach : ∀ k (hk : k < B.length),
      ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).Reachable
        ⟨B[0]'hB_ne, List.mem_toFinset.mpr (List.getElem_mem hB_ne)⟩
        ⟨B[k]'hk, List.mem_toFinset.mpr (List.getElem_mem hk)⟩)
    (hacyc : ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).IsAcyclic) :
    ((branchTreeGraph G T).induce (B.toFinset : Set ℕ)).IsTree := by
  have : Nonempty (B.toFinset : Set ℕ) :=
    ⟨⟨B[0]'hB_ne, List.mem_toFinset.mpr (List.getElem_mem hB_ne)⟩⟩
  refine ⟨SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, hacyc⟩
  obtain ⟨kx, hkx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨ky, hky, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  exact (hreach kx hkx).symm.trans (hreach ky hky)

/-! ## Section 2: `vIdxPrefix` and `vIdxClearPrefix` -/

/-- `vIdx` array after marking the first `k` vertices of `B` with their indices `0 .. k - 1`. -/
def vIdxPrefix (n : ℕ) (B : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v =>
    match (List.range k).find? (fun j => B.getD j n == v) with
    | some j => j
    | none => n

theorem vIdxPrefix_length (n : ℕ) (B : List ℕ) (k : ℕ) :
    (vIdxPrefix n B k).length = n := by simp [vIdxPrefix]

theorem vIdxPrefix_zero (n : ℕ) (B : List ℕ) :
    vIdxPrefix n B 0 = List.replicate n n := by
  apply List.ext_getElem (by simp [vIdxPrefix])
  intro i hi _; simp [vIdxPrefix]

theorem vIdxPrefix_succ {n : ℕ} {B : List ℕ} (hnd : B.Nodup) (hlt : ∀ v ∈ B, v < n)
    {k : ℕ} (hk : k < B.length) :
    vIdxPrefix n B (k + 1) = (vIdxPrefix n B k).set (B[k]'hk) k := by
  have hbk_lt : B[k]'hk < n := hlt _ (List.getElem_mem hk)
  apply List.ext_getElem (by simp [vIdxPrefix])
  intro v hv _
  have hv_lt : v < n := by simpa [vIdxPrefix] using hv
  by_cases hveq : v = B[k]'hk
  · subst hveq
    rw [List.getElem_set_self (by simp [vIdxPrefix, hbk_lt])]
    simp only [vIdxPrefix, List.getElem_map, List.getElem_range]
    rw [List.range_succ, List.find?_append]
    have hnone : (List.range k).find? (fun j => B.getD j n == B[k]'hk) = none := by
      rw [List.find?_eq_none]
      intro j hj
      have hj_lt : j < k := List.mem_range.mp hj
      simp only [beq_iff_eq]
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by wr_omega⟩) (a₂ := ⟨k, hk⟩) heq
      have : j = k := congrArg Fin.val this; wr_omega
    rw [hnone, Option.none_or, List.find?_cons, List.getD_eq_getElem _ _ hk]
    simp
  · rw [List.getElem_set_ne (by wr_omega)]
    simp only [vIdxPrefix, List.getElem_map, List.getElem_range]
    rw [List.range_succ, List.find?_append]
    cases hf : (List.range k).find? (fun j => B.getD j n == v) with
    | some j => simp
    | none =>
      rw [Option.none_or, List.find?_cons, List.getD_eq_getElem _ _ hk,
        beq_eq_false_iff_ne.mpr (Ne.symm hveq)]
      rfl

theorem vIdxPrefix_getElem {n : ℕ} {B : List ℕ} (_hnd : B.Nodup) (_hlt : ∀ v ∈ B, v < n)
    {v : ℕ} (hv : v < n) :
    ((vIdxPrefix n B B.length)[v]'(by simp [vIdxPrefix, hv]) < B.length ∧
      B[(vIdxPrefix n B B.length)[v]'(by simp [vIdxPrefix, hv])]? = some v) ∨
    ((vIdxPrefix n B B.length)[v]'(by simp [vIdxPrefix, hv]) = n ∧ v ∉ B) := by
  simp only [vIdxPrefix, List.getElem_map, List.getElem_range]
  cases hf : (List.range B.length).find? (fun j => B.getD j n == v) with
  | some j =>
    left
    have hj_lt : j < B.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hj_eq : (B.getD j n == v) = true := List.find?_some (p := fun j => B.getD j n == v) hf
    rw [beq_iff_eq, List.getD_eq_getElem _ _ hj_lt] at hj_eq
    exact ⟨hj_lt, by rw [List.getElem?_eq_getElem hj_lt, hj_eq]⟩
  | none =>
    right; refine ⟨rfl, fun hmem => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    simp at this

theorem vIdxPrefix_getElem_B {n : ℕ} {B : List ℕ} (hnd : B.Nodup) (hlt : ∀ v ∈ B, v < n)
    {k : ℕ} (hk : k < B.length) :
    (vIdxPrefix n B B.length)[B[k]'hk]'(by simp [vIdxPrefix, hlt _ (List.getElem_mem hk)]) = k := by
  have hlt_k := hlt _ (List.getElem_mem hk)
  rcases vIdxPrefix_getElem hnd hlt hlt_k with ⟨hj_lt, hj_eq⟩ | ⟨_, hnot⟩
  · rw [List.getElem?_eq_getElem hj_lt, Option.some.injEq] at hj_eq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨_, hj_lt⟩) (a₂ := ⟨k, hk⟩) hj_eq
    exact congrArg Fin.val this
  · exact absurd (List.getElem_mem hk) hnot

/-- `vIdx` array during clearing of `B[0 .. k - 1]` back to `n`. -/
def vIdxClearPrefix (n : ℕ) (B : List ℕ) (k : ℕ) : List ℕ :=
  (List.range n).map fun v =>
    match (List.range B.length).find? (fun j => decide (k ≤ j) && (B.getD j n == v)) with
    | some j => j
    | none => n

theorem vIdxClearPrefix_length (n : ℕ) (B : List ℕ) (k : ℕ) :
    (vIdxClearPrefix n B k).length = n := by simp [vIdxClearPrefix]

theorem vIdxClearPrefix_zero (n : ℕ) (B : List ℕ) :
    vIdxClearPrefix n B 0 = vIdxPrefix n B B.length := by
  apply List.ext_getElem (by simp [vIdxClearPrefix, vIdxPrefix])
  intro v hv _
  simp [vIdxClearPrefix, vIdxPrefix]

theorem vIdxClearPrefix_full (n : ℕ) (B : List ℕ) :
    vIdxClearPrefix n B B.length = List.replicate n n := by
  apply List.ext_getElem (by simp [vIdxClearPrefix])
  intro v hv _
  simp only [vIdxClearPrefix, List.getElem_map, List.getElem_range, List.getElem_replicate]
  have hnone : (List.range B.length).find? (fun j => decide (B.length ≤ j) && (B.getD j n == v)) = none := by
    rw [List.find?_eq_none]
    intro j hj
    have := List.mem_range.mp hj
    simp [show ¬ (B.length ≤ j) by wr_omega]
  rw [hnone]

private lemma list_find?_congr {α : Type*} {l : List α} {p q : α → Bool}
    (hpq : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, hpq x List.mem_cons_self]
    cases q x
    · exact ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))
    · rfl

theorem vIdxClearPrefix_succ {n : ℕ} {B : List ℕ} (hnd : B.Nodup) (hlt : ∀ v ∈ B, v < n)
    {k : ℕ} (hk : k < B.length) :
    vIdxClearPrefix n B (k + 1) = (vIdxClearPrefix n B k).set (B[k]'hk) n := by
  have hbk_lt : B[k]'hk < n := hlt _ (List.getElem_mem hk)
  apply List.ext_getElem (by simp [vIdxClearPrefix])
  intro v hv _
  have hv_lt : v < n := by simpa [vIdxClearPrefix] using hv
  by_cases hveq : v = B[k]'hk
  · subst hveq
    rw [List.getElem_set_self (by simp [vIdxClearPrefix, hbk_lt])]
    simp only [vIdxClearPrefix, List.getElem_map, List.getElem_range]
    have hnone : (List.range B.length).find? (fun j => decide (k + 1 ≤ j) && (B.getD j n == B[k]'hk)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      have hj_lt : j < B.length := List.mem_range.mp hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
      intro hge heq
      rw [List.getD_eq_getElem _ _ hj_lt] at heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, hj_lt⟩) (a₂ := ⟨k, hk⟩) heq
      have : j = k := congrArg Fin.val this; wr_omega
    rw [hnone]
  · rw [List.getElem_set_ne (by wr_omega)]
    simp only [vIdxClearPrefix, List.getElem_map, List.getElem_range]
    have heq_f : ∀ j ∈ List.range B.length,
        (decide (k + 1 ≤ j) && (B.getD j n == v)) = (decide (k ≤ j) && (B.getD j n == v)) := by
      intro j hj
      have hj_lt : j < B.length := List.mem_range.mp hj
      by_cases hjk : j = k
      · subst hjk
        rw [List.getD_eq_getElem _ _ hk, beq_eq_false_iff_ne.mpr (Ne.symm hveq)]
        simp
      · by_cases hge : k ≤ j <;> simp [hge, show k + 1 ≤ j ↔ k ≤ j by wr_omega]
    rw [list_find?_congr heq_f]

/-! ## Section 3: Local CSR degree and prefix-sum arrays -/

/-- Local CSR degree of vertex index `k < B.length` over the first `j` edges of `E`. -/
def localDeg (G : Graph) (B E : List ℕ) (j k : ℕ) : ℕ :=
  ((E.take j).filter fun eid =>
    let e := G.edges.getD eid (0, 0)
    let iu := (vIdxPrefix G.n B B.length).getD e.1 G.n
    let iv := (vIdxPrefix G.n B B.length).getD e.2 G.n
    decide (iu < B.length ∧ iv < B.length ∧ iu ≠ iv ∧ (iu = k ∨ iv = k))).length

def localDegList (G : Graph) (B E : List ℕ) (j : ℕ) : List ℕ :=
  (List.range B.length).map (localDeg G B E j)

theorem localDegList_length (G : Graph) (B E : List ℕ) (j : ℕ) :
    (localDegList G B E j).length = B.length := by simp [localDegList]

theorem localDegList_zero (G : Graph) (B E : List ℕ) :
    localDegList G B E 0 = List.replicate B.length 0 := by
  apply List.ext_getElem (by simp [localDegList])
  intro k hk _; simp [localDegList, localDeg]

theorem localDeg_mono (G : Graph) (B E : List ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (k : ℕ) :
    localDeg G B E j₁ k ≤ localDeg G B E j₂ k := by
  unfold localDeg
  exact List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist_take_left h))

theorem localDeg_succ (G : Graph) (B E : List ℕ) {j : ℕ} (hj : j < E.length) (k : ℕ) :
    let e := G.edges.getD (E[j]'hj) (0, 0)
    let iu := (vIdxPrefix G.n B B.length).getD e.1 G.n
    let iv := (vIdxPrefix G.n B B.length).getD e.2 G.n
    localDeg G B E (j + 1) k =
      localDeg G B E j k + if iu < B.length ∧ iv < B.length ∧ iu ≠ iv ∧ (iu = k ∨ iv = k) then 1 else 0 := by
  unfold localDeg
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  by_cases h :
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n ≠
        (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n ∧
      ((vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n = k ∨
        (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n = k)
  · have hd : decide _ = true := decide_eq_true h
    rw [hd]; simp only [↓reduceIte, List.length_singleton]
    exact congrArg (_ + ·) (ite_eq_left_iff.mpr fun hn => absurd h hn).symm
  · have hd : decide _ = false := decide_eq_false h
    rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
    exact congrArg (_ + ·) (ite_eq_right_iff.mpr fun hp => absurd hp h).symm

private lemma list_map_sum_le {l : List ℕ} {f g : ℕ → ℕ} (hfg : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))

theorem sum_localDeg_le (G : Graph) (B E : List ℕ) (j : ℕ) :
    ((List.range B.length).map (localDeg G B E j)).sum ≤ 2 * min j E.length := by
  induction j with
  | zero =>
    have hz : ((List.range B.length).map (localDeg G B E 0)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨k, _, rfl⟩ := ha
      simp [localDeg]
    wr_omega
  | succ j ih =>
    by_cases hj : j < E.length
    · wr_set e := G.edges.getD (E[j]'hj) (0, 0)
      wr_set iu := (vIdxPrefix G.n B B.length).getD e.1 G.n
      wr_set iv := (vIdxPrefix G.n B B.length).getD e.2 G.n
      have hmap : (List.range B.length).map (localDeg G B E (j + 1)) =
          (List.range B.length).map fun k =>
            localDeg G B E j k + if iu < B.length ∧ iv < B.length ∧ iu ≠ iv ∧ (iu = k ∨ iv = k) then 1 else 0 := by
        apply List.map_congr_left; intro k _; exact localDeg_succ G B E hj k
      have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons x xs ih' => simp [ih']; wr_omega
      rw [hmap, hsum_add]
      have hinc : ((List.range B.length).map fun k =>
          if iu < B.length ∧ iv < B.length ∧ iu ≠ iv ∧ (iu = k ∨ iv = k) then 1 else 0).sum ≤ 2 := by
        have hle1 : ∀ (x : ℕ), ((List.range B.length).map fun k => if k = x then 1 else 0).sum ≤ 1 := by
          intro x
          have : ∀ m, ((List.range m).map fun k => if k = x then 1 else 0).sum ≤ 1 := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              by_cases hmx : m = x
              · subst hmx
                have hz : ((List.range m).map fun k => if k = m then 1 else 0).sum = 0 := by
                  rw [List.sum_eq_zero_iff]; intro a ha
                  simp only [List.mem_map, List.mem_range] at ha
                  obtain ⟨k, hk, rfl⟩ := ha; simp [show k ≠ m by wr_omega]
                simp [hz]
              · simp [hmx]; exact ihm
          exact this B.length
        have hpt : ((List.range B.length).map fun k =>
            if iu < B.length ∧ iv < B.length ∧ iu ≠ iv ∧ (iu = k ∨ iv = k) then 1 else 0).sum ≤
            ((List.range B.length).map fun k => (if k = iu then 1 else 0) + (if k = iv then 1 else 0)).sum :=
          list_map_sum_le fun k _ => by split_ifs <;> wr_omega
        have := hsum_add (List.range B.length) (fun k => if k = iu then 1 else 0) (fun k => if k = iv then 1 else 0)
        have h1 := hle1 iu; have h2 := hle1 iv; wr_omega
      wr_omega
    · have heq : E.take (j + 1) = E.take j := by
        rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega)]
      have : (List.range B.length).map (localDeg G B E (j + 1)) = (List.range B.length).map (localDeg G B E j) := by
        apply List.map_congr_left; intro k _; unfold localDeg; rw [heq]
      rw [this]; wr_omega

/-- Prefix sums of `localDeg G B E E.length` up to index `k ≤ B.length`. -/
def localOff (G : Graph) (B E : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map (localDeg G B E E.length)).sum

theorem localOff_succ (G : Graph) (B E : List ℕ) (k : ℕ) :
    localOff G B E (k + 1) = localOff G B E k + localDeg G B E E.length k := by
  unfold localOff
  rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

theorem localOff_mono (G : Graph) (B E : List ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    localOff G B E k₁ ≤ localOff G B E k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [localOff_succ]; wr_omega

theorem localOff_le_two_mul (G : Graph) (B E : List ℕ) {k : ℕ} (hk : k ≤ B.length) :
    localOff G B E k ≤ 2 * E.length :=
  le_trans (localOff_mono G B E hk) (by simpa [localOff] using sum_localDeg_le G B E E.length)

theorem localDegList_succ_noop {G : Graph} {B E : List ℕ} {j : ℕ} (hj : j < E.length)
    (hno : ¬ ((vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n ≠
        (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n)) :
    localDegList G B E (j + 1) = localDegList G B E j := by
  apply List.ext_getElem (by simp [localDegList])
  intro x hx _
  simp only [localDegList, List.getElem_map, List.getElem_range]
  rw [localDeg_succ G B E hj x]
  have hnot : ¬ ((vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n < B.length ∧
      (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n ≠
        (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n ∧
      ((vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n = x ∨
        (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n = x)) :=
    fun ⟨h1, h2, h3, _⟩ => hno ⟨h1, h2, h3⟩
  rw [ite_eq_right (fun h => absurd h hnot), Nat.add_zero]

theorem localDegList_succ_inc {G : Graph} {B E : List ℕ} {j : ℕ} (hj : j < E.length)
    {iu iv : ℕ}
    (hiu : iu = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).1 G.n)
    (hiv : iv = (vIdxPrefix G.n B B.length).getD (G.edges.getD (E[j]'hj) (0, 0)).2 G.n)
    (hiu_lt : iu < B.length) (hiv_lt : iv < B.length) (hne : iu ≠ iv) :
    ((localDegList G B E j).set iu (localDeg G B E j iu + 1)).set iv (localDeg G B E j iv + 1) =
      localDegList G B E (j + 1) := by
  apply List.ext_getElem (by simp [localDegList])
  intro x hx _
  have hx_lt : x < B.length := by simpa [localDegList] using hx
  by_cases hxv : x = iv
  · subst x
    rw [List.getElem_set_self (by simp [localDegList]; wr_omega)]
    simp only [localDegList, List.getElem_map, List.getElem_range]
    rw [localDeg_succ G B E hj iv, ← hiu, ← hiv]
    simp only [hiu_lt, hiv_lt, hne, ne_eq, not_false_eq_true, or_true, and_self, ↓reduceIte]
  · rw [List.getElem_set_ne (by wr_omega)]
    by_cases hxu : x = iu
    · subst x
      rw [List.getElem_set_self (by simp [localDegList]; wr_omega)]
      simp only [localDegList, List.getElem_map, List.getElem_range]
      rw [localDeg_succ G B E hj iu, ← hiu, ← hiv]
      simp only [hiu_lt, hiv_lt, hne, ne_eq, not_false_eq_true, true_or, and_self, ↓reduceIte]
    · rw [List.getElem_set_ne (by wr_omega)]
      simp only [localDegList, List.getElem_map, List.getElem_range]
      rw [localDeg_succ G B E hj x, ← hiu, ← hiv]
      rw [ite_eq_right (fun ⟨_, _, _, h⟩ => by wr_omega), Nat.add_zero]

theorem graph_encode_len_trim (G : Graph) : G.encode.length = 2 + 2 * G.m := by
  have hflat : ∀ (es : List (ℕ × ℕ)), (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
    intro es; induction es with
    | nil => simp
    | cons _ t ih => simp [ih]; wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2]).length = 2 + 2 * G.edges.length
  simp only [List.length_cons, hflat]; wr_omega

theorem graph_enc_edge1_getD (G : Graph) {eid : ℕ} (heid : eid < G.m) :
    G.encode[2 + eid + eid]'(by rw [graph_encode_len_trim]; wr_omega) = (G.edges.getD eid (0, 0)).1 := by
  rw [List.getD_eq_getElem _ _ heid]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k]'(by
        have : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
          clear hk; induction es with | nil => simp | cons _ t ih => simp [ih]; wr_omega
        wr_omega) = (es[k]'hk).1 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons _ t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        have hk' : k < t.length := by simpa using hk
        have := ih k hk'
        simpa [List.flatMap_cons, show 2 * (k + 1) = (2 * k + 1) + 1 by wr_omega] using this
  have hidx : 2 + eid + eid = (2 * eid + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + eid + eid]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  exact hflat G.edges eid heid

theorem graph_enc_edge2_getD (G : Graph) {eid : ℕ} (heid : eid < G.m) :
    G.encode[2 + eid + eid + 1]'(by rw [graph_encode_len_trim]; wr_omega) = (G.edges.getD eid (0, 0)).2 := by
  rw [List.getD_eq_getElem _ _ heid]
  have hflat : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (es.flatMap fun e => [e.1, e.2])[2 * k + 1]'(by
        have : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
          clear hk; induction es with | nil => simp | cons _ t ih => simp [ih]; wr_omega
        wr_omega) = (es[k]'hk).2 := by
    intro es; induction es with
    | nil => intro _ hk; simp at hk
    | cons _ t ih =>
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        have hk' : k < t.length := by simpa using hk
        have := ih k hk'
        simpa [List.flatMap_cons, show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by wr_omega] using this
  have hidx : 2 + eid + eid + 1 = ((2 * eid + 1) + 1) + 1 := by wr_omega
  change (G.n :: G.m :: G.edges.flatMap fun e => [e.1, e.2])[2 + eid + eid + 1]'_ = _
  simp only [hidx, List.getElem_cons_succ]
  exact hflat G.edges eid heid

end MinorDecomp
