module

public import MinorDecomp.Dyn.WramRefineGraftPot
public import MinorDecomp.Dyn.WramRefineGraftCSR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Semantic Bridge — Phase 1 (`WramRefineGraftBridge1`)

Connects the Phase 1 Word-RAM pure models (`WramRefineGraftExtract1`, `WramRefineGraftExtract2`,
`WramRefineGraftCSR`) to the mathematical objects of `RefineSteps.lean`, `WramRefineGraftMath.lean`,
and `WramRefineGraftPot.lean`:

1. `refGraft_bfsPrefix_spec`: `refGraftBfsPrefixIter` visits every node of a root-containing
   prefix `F` exactly once in top-down BFS order (`parent` precedes `child`).
2. `refGraft_assignIds_spec`: `refGraftAssignIdsModel` builds a dense bijection
   `Fin numV ≃ (D.bags F \ X)` encoded in `(mapV, vertOfId)`.
3. `refGraft_collectGEdges_spec`: `refGraftCollectGEdgesModel` collects every undirected edge
   `s(u, v) ∈ ⋃_{t ∈ F} AT.edges t` (`u < v`) into `(edgeU, edgeV)[0..nEdges)`.
4. `refGraft_emitHx_addBlk_spec`: `refGraftEmitHxEdgesModel` + `refGraftAddBlkEdgesModel` emit
   exactly the symmetric adjacency list of `explorationGraph G VG D Tpref X` on
   `(D.bags F \ X) ⊕ B` and tag `inBlk[nid b] = bIdx + 1`.
5. `refGraft_bfsComps_spec`: `refGraftBfsCompsModel` on any symmetric CSR graph computes exact
   connected components (`compId[u] = compId[v] ↔ Reachable u v`), partitioning
   `Fin (numV + nBlk)` into unblocked collected components (`isUnb = 1`) and isolated blockages
   (`isUnb = 0`), yielding a bijection `Fin numComps ≃ refGraftUnits G VG D Tpref X`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Generic Prefix BFS Correctness (`refGraftBfsPrefixIter`) -/

section RefGraftBfsPrefixBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `refGraftBfsPrefixIter` preserves already-written queue entries `< tail`. -/
lemma refGraftBfsPrefixIter_prefix_eq (cap : ℕ) (leftL rightL inFL : List ℕ)
    (q0 : List ℕ) :
    ∀ k, (refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 q0).2.1 ≤ q0.length →
      ∀ (i : ℕ), i < (refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 q0).2.1 →
      ∀ m, k ≤ m →
        (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.1 ≤ q0.length →
        (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.2.getD i 0 =
          (refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 q0).2.2.getD i 0 := by
  intro k hq i hi m hkm hm_le
  induction m with
  | zero =>
    have hk0 : k = 0 := by wr_omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkeq : k = m + 1
    · subst hkeq; rfl
    · have hkm' : k ≤ m := by wr_omega
      have hlen_m : (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.2.length = q0.length :=
        refGraftBfsPrefixIter_length ..
      have hstep_mono : (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.1 ≤
          (refGraftBfsPrefixIter cap leftL rightL inFL (m + 1) 0 1 q0).2.1 := by
        dsimp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep]
        split_ifs <;> wr_omega
      have hm_le' : (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.1 ≤ q0.length :=
        le_trans hstep_mono hm_le
      have hk_le_m : (refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 q0).2.1 ≤
          (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.1 := by
        clear ih hm_le hm_le' hstep_mono hlen_m
        induction m with
        | zero =>
          have hk0 : k = 0 := (by wr_omega)
          subst hk0; exact le_rfl
        | succ m' ihm =>
          by_cases h' : k = m' + 1
          · subst h'; exact le_rfl
          · have h1 := ihm (by wr_omega)
            dsimp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep]
            split_ifs <;> wr_omega
      have hi_lt_m : i < (refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0).2.1 :=
        lt_of_lt_of_le hi hk_le_m
      rw [← ih hkm' hm_le']
      dsimp only [refGraftBfsPrefixIter, refGraftBfsPrefixStep]
      wr_set rm := refGraftBfsPrefixIter cap leftL rightL inFL m 0 1 q0
      wr_set u := rm.2.2.getD rm.1 0
      wr_set lc := leftL.getD u cap
      wr_set rc := rightL.getD u cap
      wr_set c1 := lc < cap ∧ inFL.getD lc 0 = 1
      wr_set c2 := rc < cap ∧ inFL.getD rc 0 = 1
      wr_set q1 := if c1 then rm.2.2.set rm.2.1 lc else rm.2.2
      wr_set t1 := if c1 then rm.2.1 + 1 else rm.2.1
      have hq1_get : q1.getD i 0 = rm.2.2.getD i 0 := by
        dsimp only [q1]; split_ifs
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen_m]; wr_omega),
            List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hlen_m]; wr_omega)]
        · rfl
      have hq1_len : q1.length = q0.length := by
        dsimp only [q1]; split_ifs <;> simp [hlen_m]
      have ht1_ge : rm.2.1 ≤ t1 := by dsimp only [t1]; split_ifs <;> wr_omega
      change (if c2 then q1.set t1 rc else q1).getD i 0 = rm.2.2.getD i 0
      by_cases h2 : c2
      · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hq1_len]; wr_omega),
          List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ _ (by rw [hq1_len]; wr_omega), hq1_get]
      · rw [ite_eq_right_iff.mpr fun h => absurd h h2]; exact hq1_get

omit [Fintype V] in
/-- Pure correctness of `refGraftBfsPrefixIter` on an active binary TD `AT` and root-containing
prefix `F`: terminates at step `F.card` with `tail = F.card`, visiting each `t ∈ F` once in
top-down (non-decreasing depth) order. -/
theorem refGraft_bfsPrefix_spec
    {AT : AnnotatedTD V} {cap : ℕ} {leftL rightL inFL qInit : List ℕ} {nid : V → ℕ}
    {F : Finset V}
    (hpref : AT.tree.IsPrefix F) (hrootF : AT.tree.root ∈ F)
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hleft : ∀ x : V, leftL.getD (nid x) cap < cap →
      ∃ c : V, nid c = leftL.getD (nid x) cap ∧ AT.tree.parent c = some x)
    (hright : ∀ x : V, rightL.getD (nid x) cap < cap →
      ∃ c : V, nid c = rightL.getD (nid x) cap ∧ AT.tree.parent c = some x)
    (hdisj : ∀ x : V, leftL.getD (nid x) cap < cap → rightL.getD (nid x) cap < cap →
      leftL.getD (nid x) cap ≠ rightL.getD (nid x) cap)
    (hch : ∀ x c : V, AT.tree.parent c = some x →
      nid c = leftL.getD (nid x) cap ∨ nid c = rightL.getD (nid x) cap)
    (hinF : ∀ x : V, inFL.getD (nid x) 0 = if x ∈ F then 1 else 0)
    (hqL : F.card ≤ qInit.length) :
    let q0 := qInit.set 0 (nid AT.tree.root)
    let st := fun k => refGraftBfsPrefixIter cap leftL rightL inFL k 0 1 q0
    (∀ k < F.card,
      k < (st k).2.1 ∧ (st k).2.1 ≤ F.card ∧
      (st (k + 1)).2.1 ≤ F.card ∧ (st k).2.2.getD k 0 < cap) ∧
    (st F.card).2.1 = F.card ∧
    ((st F.card).2.2.take F.card).Nodup ∧
    (∀ s, s ∈ (st F.card).2.2.take F.card ↔ ∃ x ∈ F, nid x = s) ∧
    (∀ i j, i < F.card → j < F.card → ∀ x y : V,
      (st F.card).2.2.getD i 0 = nid x → (st F.card).2.2.getD j 0 = nid y →
      AT.tree.parent y = some x → i < j) := by
  intro q0 st
  have hF_pos : 0 < F.card := Finset.card_pos.mpr ⟨AT.tree.root, hrootF⟩
  have hq0_len : q0.length = qInit.length := List.length_set
  -- Main invariant for `k ≤ F.card`:
  -- (a) `tail ≤ F.card`,
  -- (b) `q.take tail` is `Nodup`,
  -- (c) every element of `q.take tail` is `nid x` for some `x ∈ F`,
  -- (d) for every `j < k` and `c ∈ F` with `parent c = some x` (`q[j] = nid x`), `nid c ∈ q.take tail`
  --     at some index `> j`,
  -- (e) for every `j < tail` (`q[j] = nid y`), either `y = root` (`j = 0`) or `∃ i < min j k` with
  --     `q[i] = nid (parent y)`.
  have hInv : ∀ k ≤ F.card,
      let r := st k
      r.2.1 ≤ F.card ∧
      (r.2.2.take r.2.1).Nodup ∧
      (∀ i < r.2.1, ∃ x ∈ F, r.2.2.getD i 0 = nid x) ∧
      (∀ j < k, ∀ x : V, r.2.2.getD j 0 = nid x →
        ∀ c ∈ F, AT.tree.parent c = some x → ∃ i < r.2.1, j < i ∧ r.2.2.getD i 0 = nid c) ∧
      (∀ j < r.2.1, ∀ y : V, r.2.2.getD j 0 = nid y →
        (y = AT.tree.root ∧ j = 0) ∨
        ∃ p : V, AT.tree.parent y = some p ∧ ∃ i < k, i < j ∧ r.2.2.getD i 0 = nid p) ∧
      (k < F.card → k < r.2.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (st 0).2.2.getD 0 0 = nid AT.tree.root := by
        dsimp only [st, refGraftBfsPrefixIter, q0]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega), List.getElem_set_self]
      have htake1 : (st 0).2.2.take 1 = [nid AT.tree.root] := by
        dsimp only [st, refGraftBfsPrefixIter] at h0 ⊢
        apply List.ext_getElem
        · simp [hq0_len]; wr_omega
        · intro i h1 h2
          have hi0 : i = 0 := by simp at h2; wr_omega
          subst hi0
          rw [List.getElem_take, List.getElem_singleton]
          have h0' : q0[0]'(by rw [hq0_len]; wr_omega) = nid AT.tree.root := by
            rw [← List.getD_eq_getElem _ 0 (by rw [hq0_len]; wr_omega)]; exact h0
          exact h0'
      refine ⟨by dsimp only [st, refGraftBfsPrefixIter]; wr_omega,
        by change ((st 0).2.2.take 1).Nodup; rw [htake1]; simp,
        fun i hi => by
          dsimp only [st, refGraftBfsPrefixIter] at hi ⊢
          have hi0 : i = 0 := by wr_omega
          subst hi0; exact ⟨AT.tree.root, hrootF, h0⟩,
        fun j hj => by wr_omega,
        fun j hj y hy => by
          dsimp only [st, refGraftBfsPrefixIter] at hj ⊢
          have hj0 : j = 0 := by wr_omega
          subst hj0; left; exact ⟨hinj (hy.symm.trans h0), rfl⟩,
        fun _ => by dsimp only [st, refGraftBfsPrefixIter]; wr_omega⟩
    | succ k ih =>
      intro hk1
      obtain ⟨ht_le, hnd, hmemF, hexp, hparPrev, hlt_t⟩ := ih (by wr_omega)
      have hk_lt_t : k < (st k).2.1 := hlt_t (by wr_omega)
      wr_set rk := st k
      have hhead_k : rk.1 = k := by
        dsimp only [rk, st]; rw [refGraftBfsPrefixIter_head]; wr_omega
      have hqlen_k : rk.2.2.length = qInit.length := by
        dsimp only [rk, st]; rw [refGraftBfsPrefixIter_length, hq0_len]
      obtain ⟨uV, huF, hu_eq⟩ := hmemF k hk_lt_t
      wr_set lc := leftL.getD (nid uV) cap
      wr_set rc := rightL.getD (nid uV) cap
      wr_set c1 := lc < cap ∧ inFL.getD lc 0 = 1
      wr_set c2 := rc < cap ∧ inFL.getD rc 0 = 1
      have hstep : st (k + 1) =
          (k + 1,
           if c2 then (if c1 then rk.2.1 + 1 else rk.2.1) + 1
           else (if c1 then rk.2.1 + 1 else rk.2.1),
           if c2 then (if c1 then rk.2.2.set rk.2.1 lc else rk.2.2).set
             (if c1 then rk.2.1 + 1 else rk.2.1) rc
           else (if c1 then rk.2.2.set rk.2.1 lc else rk.2.2)) := by
        dsimp only [st, refGraftBfsPrefixIter, refGraftBfsPrefixStep]
        rw [hhead_k, hu_eq]
      -- Neither child (if valid & in F) is already in `rk.2.2.take rk.2.1`:
      have hnot_in : ∀ c : V, AT.tree.parent c = some uV →
          ∀ j < rk.2.1, rk.2.2.getD j 0 ≠ nid c := by
        intro c hpc j hj hEq
        rcases hparPrev j hj c hEq with ⟨hc_root, _⟩ | ⟨p', hp', i, hik, _, hi_eq⟩
        · rw [hc_root, AT.tree.parent_root] at hpc; cases hpc
        · rw [hpc] at hp'; cases hp'
          have hki : i = k := by
            have h1 := List.nodup_iff_injective_getElem.mp hnd
            have hi_lt' : i < (rk.2.2.take rk.2.1).length := by rw [List.length_take, hqlen_k]; wr_omega
            have hk_lt' : k < (rk.2.2.take rk.2.1).length := by rw [List.length_take, hqlen_k]; wr_omega
            have h_eq : (rk.2.2.take rk.2.1)[i]'hi_lt' = (rk.2.2.take rk.2.1)[k]'hk_lt' := by
              rw [List.getElem_take, List.getElem_take,
                ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega),
                hi_eq, hu_eq]
            exact congrArg Fin.val (h1 (a₁ := ⟨i, hi_lt'⟩) (a₂ := ⟨k, hk_lt'⟩) h_eq)
          wr_omega
      have hc1_child : c1 → ∃ c ∈ F, nid c = lc ∧ AT.tree.parent c = some uV := by
        intro ⟨hlc_lt, hlc_in⟩
        obtain ⟨c, hc_eq, hc_par⟩ := hleft uV hlc_lt
        have hcF : c ∈ F := by
          by_contra hn
          have := hinF c; rw [hc_eq, hlc_in, ite_eq_right_iff.mpr fun h => absurd h hn] at this
          wr_omega
        exact ⟨c, hcF, hc_eq, hc_par⟩
      have hc2_child : c2 → ∃ c ∈ F, nid c = rc ∧ AT.tree.parent c = some uV := by
        intro ⟨hrc_lt, hrc_in⟩
        obtain ⟨c, hc_eq, hc_par⟩ := hright uV hrc_lt
        have hcF : c ∈ F := by
          by_contra hn
          have := hinF c; rw [hc_eq, hrc_in, ite_eq_right_iff.mpr fun h => absurd h hn] at this
          wr_omega
        exact ⟨c, hcF, hc_eq, hc_par⟩
      -- Helper for extending a Nodup list of elements in `nid '' F` by one fresh element in `nid '' F`:
      have hcard_bound : ∀ (xs : List ℕ), xs.Nodup → (∀ s ∈ xs, ∃ x ∈ F, nid x = s) →
          xs.length ≤ F.card := by
        intro xs hxs_nd hxs_F
        have hsub : xs.toFinset ⊆ F.image nid := fun s hs => by
          obtain ⟨x, hxF, rfl⟩ := hxs_F s (List.mem_toFinset.mp hs)
          exact Finset.mem_image_of_mem nid hxF
        calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hxs_nd).symm
          _ ≤ (F.image nid).card := Finset.card_le_card hsub
          _ ≤ F.card := Finset.card_image_le
      -- Compute `take` of `st (k + 1)` explicitly as `rk.2.2.take rk.2.1 ++ extra`:
      wr_set extra1 : List ℕ := if c1 then [lc] else []
      wr_set extra2 : List ℕ := if c2 then [rc] else []
      have h1_len : (rk.2.2.take rk.2.1 ++ extra1).length ≤ F.card := by
        apply hcard_bound
        · dsimp only [extra1]; split_ifs with h1
          · rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst b
            obtain ⟨c, _, hc_eq, hpc⟩ := hc1_child h1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
            rw [List.length_take, hqlen_k] at hj
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hc_eq]
            exact hnot_in c hpc j (by wr_omega)
          · simpa using hnd
        · intro s hs
          rcases List.mem_append.mp hs with h | h
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
            rw [List.length_take, hqlen_k] at hj
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
            obtain ⟨x, hxF, hx⟩ := hmemF j (by wr_omega); exact ⟨x, hxF, hx.symm⟩
          · dsimp only [extra1] at h; split_ifs at h with h1
            · simp only [List.mem_singleton] at h; subst s
              obtain ⟨c, hcF, hc_eq, _⟩ := hc1_child h1; exact ⟨c, hcF, hc_eq⟩
            · cases h
      have ht1_le : (if c1 then rk.2.1 + 1 else rk.2.1) ≤ F.card := by
        have hlen_t : (rk.2.2.take rk.2.1).length = rk.2.1 := by rw [List.length_take, hqlen_k]; wr_omega
        rw [List.length_append, hlen_t] at h1_len
        dsimp only [extra1] at h1_len; split_ifs at h1_len ⊢ <;> simp at h1_len <;> wr_omega
      have h2_nd : (rk.2.2.take rk.2.1 ++ extra1 ++ extra2).Nodup := by
        have hnd1 : (rk.2.2.take rk.2.1 ++ extra1).Nodup := by
          dsimp only [extra1]; split_ifs with h1
          · rw [List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst b
            obtain ⟨c, _, hc_eq, hpc⟩ := hc1_child h1
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
            rw [List.length_take, hqlen_k] at hj
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hc_eq]
            exact hnot_in c hpc j (by wr_omega)
          · simpa using hnd
        dsimp only [extra2]; split_ifs with h2
        · rw [List.nodup_append]
          refine ⟨hnd1, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst b
          obtain ⟨c, _, hc_eq, hpc⟩ := hc2_child h2
          rcases List.mem_append.mp ha with ha1 | ha2
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha1
            rw [List.length_take, hqlen_k] at hj
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hc_eq]
            exact hnot_in c hpc j (by wr_omega)
          · dsimp only [extra1] at ha2; split_ifs at ha2 with h1
            · simp only [List.mem_singleton] at ha2; subst a
              exact hdisj uV h1.1 h2.1
            · cases ha2
        · simpa using hnd1
      have h2_memF : ∀ s ∈ rk.2.2.take rk.2.1 ++ extra1 ++ extra2, ∃ x ∈ F, nid x = s := by
        intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · rcases List.mem_append.mp hs1 with h | h
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
            rw [List.length_take, hqlen_k] at hj
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
            obtain ⟨x, hxF, hx⟩ := hmemF j (by wr_omega); exact ⟨x, hxF, hx.symm⟩
          · dsimp only [extra1] at h; split_ifs at h with h1
            · simp only [List.mem_singleton] at h; subst s
              obtain ⟨c, hcF, hc_eq, _⟩ := hc1_child h1; exact ⟨c, hcF, hc_eq⟩
            · cases h
        · dsimp only [extra2] at hs2; split_ifs at hs2 with h2
          · simp only [List.mem_singleton] at hs2; subst s
            obtain ⟨c, hcF, hc_eq, _⟩ := hc2_child h2; exact ⟨c, hcF, hc_eq⟩
          · cases hs2
      have h2_len_le : (rk.2.2.take rk.2.1 ++ extra1 ++ extra2).length ≤ F.card :=
        hcard_bound _ h2_nd h2_memF
      have htake_step : (st (k + 1)).2.2.take (st (k + 1)).2.1 =
          rk.2.2.take rk.2.1 ++ extra1 ++ extra2 := by
        rw [hstep]; dsimp only [extra1, extra2]
        have hlen_t : (rk.2.2.take rk.2.1).length = rk.2.1 := by rw [List.length_take, hqlen_k]; wr_omega
        rw [List.length_append, List.length_append, hlen_t] at h2_len_le
        dsimp only [extra1, extra2] at h2_len_le
        apply List.ext_getElem
        · by_cases h_c2 : c2 <;> by_cases h_c1 : c1 <;>
            simp [h_c1, h_c2, hqlen_k, hlen_t] at h2_len_le ⊢ <;> wr_omega
        · intro i h1 h2
          rw [List.getElem_take]
          by_cases hi1 : i < rk.2.1
          · by_cases h_c2 : c2 <;> by_cases h_c1 : c1 <;>
              simp only [h_c1, h_c2, ↓reduceIte] <;>
              (repeat rw [List.getElem_set_ne (by wr_omega)]) <;>
              simp [List.getElem_append_left, hlen_t, hi1]
          · by_cases h_c2 : c2 <;> by_cases h_c1 : c1
            · simp only [h_c1, h_c2, ↓reduceIte] at h2 ⊢
              by_cases hi_eq : i = rk.2.1
              · subst i; rw [List.getElem_set_ne (by wr_omega), List.getElem_set_self]
                simp [List.getElem_append_right, hlen_t]
              · have hi_eq2 : i = rk.2.1 + 1 := by simp [hlen_t] at h2; wr_omega
                subst i; rw [List.getElem_set_self]
                rw [List.getElem_append_right (by simp [hlen_t])]
                simp [hlen_t]
            · simp only [h_c1, h_c2, ↓reduceIte] at h2 ⊢
              have hi_eq : i = rk.2.1 := by simp [hlen_t] at h2; wr_omega
              subst i; rw [List.getElem_set_self]
              rw [List.getElem_append_right (by simp [hlen_t])]
              simp [hlen_t]
            · simp only [h_c1, h_c2, ↓reduceIte] at h2 ⊢
              have hi_eq : i = rk.2.1 := by simp [hlen_t] at h2; wr_omega
              subst i; rw [List.getElem_set_self]
              simp [List.getElem_append_right, hlen_t]
            · simp only [h_c1, h_c2, ↓reduceIte] at h2; simp [hlen_t] at h2; wr_omega
      have ht_new_le : (st (k + 1)).2.1 ≤ F.card := by
        have hlen_t : (rk.2.2.take rk.2.1).length = rk.2.1 := by rw [List.length_take, hqlen_k]; wr_omega
        rw [hstep]; dsimp only
        rw [List.length_append, List.length_append, hlen_t] at h2_len_le
        dsimp only [extra1, extra2] at h2_len_le
        by_cases h_c2 : c2 <;> by_cases h_c1 : c1 <;>
          simp only [h_c1, h_c2, ↓reduceIte] at h2_len_le ⊢ <;> simp at h2_len_le <;> wr_omega
      have hget_old : ∀ j < rk.2.1, (st (k + 1)).2.2.getD j 0 = rk.2.2.getD j 0 := fun j hj =>
        refGraftBfsPrefixIter_prefix_eq cap leftL rightL inFL q0 k
          (by change rk.2.1 ≤ q0.length; rw [hq0_len]; wr_omega) j hj (k + 1) (by wr_omega)
          (by change (st (k + 1)).2.1 ≤ q0.length; rw [hq0_len]; wr_omega)
      have hmemF' : ∀ i < (st (k + 1)).2.1, ∃ x ∈ F, (st (k + 1)).2.2.getD i 0 = nid x := by
        intro i hi
        have hql : (st (k + 1)).2.2.length = qInit.length := by
          dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
        have hi' : i < ((st (k + 1)).2.2.take (st (k + 1)).2.1).length := by
          rw [List.length_take, hql]; wr_omega
        have hmem : ((st (k + 1)).2.2.take (st (k + 1)).2.1)[i]'hi' ∈ rk.2.2.take rk.2.1 ++ extra1 ++ extra2 := by
          rw [← htake_step]; exact List.getElem_mem hi'
        obtain ⟨x, hxF, hx⟩ := h2_memF _ hmem
        refine ⟨x, hxF, ?_⟩
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
        rw [List.getElem_take] at hx; exact hx.symm
      have hexp' : ∀ j < k + 1, ∀ x : V, (st (k + 1)).2.2.getD j 0 = nid x →
          ∀ c ∈ F, AT.tree.parent c = some x →
            ∃ i < (st (k + 1)).2.1, j < i ∧ (st (k + 1)).2.2.getD i 0 = nid c := by
        intro j hj x hx c hcF hpc
        have hql : (st (k + 1)).2.2.length = qInit.length := by
          dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
        by_cases hjk : j < k
        · have hx' : rk.2.2.getD j 0 = nid x := by rw [← hget_old j (by wr_omega), hx]
          obtain ⟨i, hi_lt, hji, hi_eq⟩ := hexp j hjk x hx' c hcF hpc
          have htm : rk.2.1 ≤ (st (k + 1)).2.1 := by
            rw [hstep]; dsimp only; split_ifs <;> wr_omega
          exact ⟨i, lt_of_lt_of_le hi_lt htm, hji, (hget_old i hi_lt).trans hi_eq⟩
        · have hjeq : j = k := by wr_omega
          subst j
          have hxu : x = uV := hinj (by rw [← hx, hget_old k hk_lt_t, hu_eq])
          subst x
          have hinc : inFL.getD (nid c) 0 = 1 := by rw [hinF c, ite_eq_left_iff.mpr fun h => absurd hcF h]
          rcases hch uV c hpc with hcl | hcr
          · have h1 : c1 := ⟨by dsimp only [c1, lc]; rw [← hcl]; exact hlt c,
                by dsimp only [c1, lc]; rw [← hcl]; exact hinc⟩
            have hmem_ex : nid c ∈ rk.2.2.take rk.2.1 ++ extra1 ++ extra2 := by
              apply List.mem_append_left; apply List.mem_append_right
              rw [hcl]; simp [extra1, lc, h1]
            rw [← htake_step] at hmem_ex
            obtain ⟨i, hi, hi_val⟩ := List.mem_iff_getElem.mp hmem_ex
            rw [List.length_take, hql] at hi
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)] at hi_val
            have hi_ge : rk.2.1 ≤ i := by
              by_contra hlt_i
              exact hnot_in c hpc i (by wr_omega) ((hget_old i (by wr_omega)).symm.trans hi_val)
            exact ⟨i, by wr_omega, by wr_omega, hi_val⟩
          · have h2 : c2 := ⟨by dsimp only [c2, rc]; rw [← hcr]; exact hlt c,
                by dsimp only [c2, rc]; rw [← hcr]; exact hinc⟩
            have hmem_ex : nid c ∈ rk.2.2.take rk.2.1 ++ extra1 ++ extra2 := by
              apply List.mem_append_right
              rw [hcr]; simp [extra2, rc, h2]
            rw [← htake_step] at hmem_ex
            obtain ⟨i, hi, hi_val⟩ := List.mem_iff_getElem.mp hmem_ex
            rw [List.length_take, hql] at hi
            rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)] at hi_val
            have hi_ge : rk.2.1 ≤ i := by
              by_contra hlt_i
              exact hnot_in c hpc i (by wr_omega) ((hget_old i (by wr_omega)).symm.trans hi_val)
            exact ⟨i, by wr_omega, by wr_omega, hi_val⟩
      have hparPrev' : ∀ j < (st (k + 1)).2.1, ∀ y : V, (st (k + 1)).2.2.getD j 0 = nid y →
          (y = AT.tree.root ∧ j = 0) ∨
          ∃ p : V, AT.tree.parent y = some p ∧ ∃ i < k + 1, i < j ∧ (st (k + 1)).2.2.getD i 0 = nid p := by
        intro j hj y hy
        by_cases hjo : j < rk.2.1
        · have hy' : rk.2.2.getD j 0 = nid y := (hget_old j hjo).symm.trans hy
          rcases hparPrev j hjo y hy' with h | ⟨p, hp, i, hik, hij, hi_eq⟩
          · exact Or.inl h
          · exact Or.inr ⟨p, hp, i, by wr_omega, hij, (hget_old i (by wr_omega)).trans hi_eq⟩
        · -- `j ≥ rk.2.1`, so `nid y` came from `extra1` or `extra2`, hence `parent y = some uV`!
          have hql : (st (k + 1)).2.2.length = qInit.length := by
            dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
          have hj' : j < ((st (k + 1)).2.2.take (st (k + 1)).2.1).length := by
            rw [List.length_take, hql]; wr_omega
          have hlen_t : (rk.2.2.take rk.2.1).length = rk.2.1 := by rw [List.length_take, hqlen_k]; wr_omega
          have hy_ex : nid y ∈ extra1 ++ extra2 := by
            have hj_app : j < (rk.2.2.take rk.2.1 ++ (extra1 ++ extra2)).length := by
              rw [← List.append_assoc, ← htake_step]; exact hj'
            have h1 : (st (k + 1)).2.2[j]'(by wr_omega) = (rk.2.2.take rk.2.1 ++ (extra1 ++ extra2))[j]'hj_app := by
              have htk : ((st (k + 1)).2.2.take (st (k + 1)).2.1)[j]'hj' = (st (k + 1)).2.2[j]'(by wr_omega) :=
                List.getElem_take
              rw [← htk]; congr 1; rw [htake_step, List.append_assoc]
            rw [List.getElem_append_right (by wr_omega)] at h1
            have hidx_ex : j - (rk.2.2.take rk.2.1).length < (extra1 ++ extra2).length := by
              rw [List.length_append] at hj_app; wr_omega
            have hmem : (extra1 ++ extra2)[j - (rk.2.2.take rk.2.1).length]'hidx_ex ∈ extra1 ++ extra2 :=
              List.getElem_mem hidx_ex
            rw [← h1, ← List.getD_eq_getElem _ 0 (by wr_omega), hy] at hmem
            exact hmem
          have hpy : AT.tree.parent y = some uV := by
            rcases List.mem_append.mp hy_ex with h1 | h2
            · dsimp only [extra1] at h1; split_ifs at h1 with hc1
              · simp only [List.mem_singleton] at h1
                obtain ⟨c, _, hc_eq, hc_par⟩ := hc1_child hc1
                rw [hinj (h1.trans hc_eq.symm)]; exact hc_par
              · cases h1
            · dsimp only [extra2] at h2; split_ifs at h2 with hc2
              · simp only [List.mem_singleton] at h2
                obtain ⟨c, _, hc_eq, hc_par⟩ := hc2_child hc2
                rw [hinj (h2.trans hc_eq.symm)]; exact hc_par
              · cases h2
          exact Or.inr ⟨uV, hpy, k, by wr_omega, by wr_omega, (hget_old k hk_lt_t).trans hu_eq⟩
      -- Finally, if `k + 1 < F.card`, then `k + 1 < (st (k + 1)).2.1` (otherwise the BFS set is
      -- closed under children in `F` and contains `root`, so it equals all of `F`, contradiction!):
      have hlt_t' : k + 1 < F.card → k + 1 < (st (k + 1)).2.1 := by
        intro hk1_lt
        by_contra hge
        have htail_le_k1 : (st (k + 1)).2.1 ≤ k + 1 := by wr_omega
        -- Every `x ∈ F` is in `(st (k + 1)).2.2.take (st (k + 1)).2.1` by induction on `AT.tree.depth x`!
        have hall : ∀ d : ℕ, ∀ x ∈ F, AT.tree.depth x = d →
            ∃ j < (st (k + 1)).2.1, (st (k + 1)).2.2.getD j 0 = nid x := by
          intro d; induction d with
          | zero =>
            intro x _ hdx
            have hx_r : x = AT.tree.root := (AT.tree.depth_eq_zero_iff).mp hdx
            subst hx_r
            have h0_eq : (st (k + 1)).2.2.getD 0 0 = nid AT.tree.root := by
              have h00 : (st 0).2.2.getD 0 0 = nid AT.tree.root := by
                dsimp only [st, refGraftBfsPrefixIter, q0]
                rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega), List.getElem_set_self]
              exact (refGraftBfsPrefixIter_prefix_eq cap leftL rightL inFL q0 0
                (by dsimp [refGraftBfsPrefixIter]; rw [hq0_len]; wr_omega)
                0 (by dsimp [refGraftBfsPrefixIter]; wr_omega) (k + 1) (Nat.zero_le _)
                (by dsimp only [st] at ht_new_le; rw [hq0_len]; wr_omega)).trans h00
            have ht_pos : 0 < (st (k + 1)).2.1 := by
              rw [hstep]; dsimp only; split_ifs <;> wr_omega
            exact ⟨0, ht_pos, h0_eq⟩
          | succ d ihd =>
            intro x hxF hdx
            cases hpx : AT.tree.parent x with
            | none =>
              have := AT.tree.parent_eq_none_iff.mp hpx
              rw [this, RootedTree.depth_root] at hdx; wr_omega
            | some p =>
              have hpF : p ∈ F := hpref x hxF p hpx
              have hdp : AT.tree.depth p = d := by
                have := AT.tree.depth_eq_succ_of_parent hpx; wr_omega
              obtain ⟨j, hj_lt, hj_eq⟩ := ihd p hpF hdp
              obtain ⟨i, hi_lt, _, hi_eq⟩ := hexp' j (by wr_omega) p hj_eq x hxF hpx
              exact ⟨i, hi_lt, hi_eq⟩
        have hF_sub : F.image nid ⊆ ((st (k + 1)).2.2.take (st (k + 1)).2.1).toFinset := by
          intro s hs
          obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨j, hj_lt, hj_eq⟩ := hall (AT.tree.depth x) x hxF rfl
          have hql : (st (k + 1)).2.2.length = qInit.length := by
            dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
          rw [List.mem_toFinset]
          have hj' : j < ((st (k + 1)).2.2.take (st (k + 1)).2.1).length := by
            rw [List.length_take, hql]; wr_omega
          have hm := List.getElem_mem hj'
          rwa [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega), hj_eq] at hm
        have hcard_ge : F.card ≤ (st (k + 1)).2.1 := by
          have hql : (st (k + 1)).2.2.length = qInit.length := by
            dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
          calc F.card = (F.image nid).card := (Finset.card_image_of_injective F hinj).symm
            _ ≤ ((st (k + 1)).2.2.take (st (k + 1)).2.1).toFinset.card := Finset.card_le_card hF_sub
            _ ≤ ((st (k + 1)).2.2.take (st (k + 1)).2.1).length := List.toFinset_card_le _
            _ = (st (k + 1)).2.1 := by rw [List.length_take, hql]; wr_omega
        wr_omega
      exact ⟨ht_new_le, by rw [htake_step]; exact h2_nd, hmemF', hexp', hparPrev', hlt_t'⟩
  -- Deduce all conclusions from `hInv`:
  obtain ⟨ht_le_fin, hnd_fin, hmemF_fin, hexp_fin, hparPrev_fin, _⟩ := hInv F.card le_rfl
  have ht_eq_fin : (st F.card).2.1 = F.card := by
    have hprev := hInv (F.card - 1) (by wr_omega)
    have hlt_prev : F.card - 1 < (st (F.card - 1)).2.1 := hprev.2.2.2.2.2 (by wr_omega)
    have hmono : (st (F.card - 1)).2.1 ≤ (st F.card).2.1 := by
      have heq : F.card = (F.card - 1) + 1 := by wr_omega
      conv_rhs => rw [heq]
      dsimp only [st, refGraftBfsPrefixIter, refGraftBfsPrefixStep]; split_ifs <;> wr_omega
    wr_omega
  have hql_fin : (st F.card).2.2.length = qInit.length := by
    dsimp only [st]; rw [refGraftBfsPrefixIter_length, hq0_len]
  refine ⟨?_, ht_eq_fin, by simpa only [ht_eq_fin] using hnd_fin, ?_, ?_⟩
  · intro k hk
    obtain ⟨htk_le, _, hmemk, _, _, hk_lt⟩ := hInv k (by wr_omega)
    obtain ⟨htk1_le, _, _, _, _, _⟩ := hInv (k + 1) (by wr_omega)
    obtain ⟨x, _, hx_eq⟩ := hmemk k (hk_lt hk)
    exact ⟨hk_lt hk, htk_le, htk1_le, by rw [hx_eq]; exact hlt x⟩
  · intro s
    have htake_eq : (st F.card).2.2.take F.card = (st F.card).2.2.take (st F.card).2.1 := by
      rw [ht_eq_fin]
    rw [htake_eq]
    constructor
    · intro hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [List.length_take, hql_fin] at hi
      rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      obtain ⟨x, hxF, hx_eq⟩ := hmemF_fin i (by wr_omega)
      exact ⟨x, hxF, hx_eq.symm⟩
    · rintro ⟨x, hxF, rfl⟩
      have hsub : ((st F.card).2.2.take (st F.card).2.1).toFinset ⊆ F.image nid := by
        intro s' hs'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs')
        rw [List.length_take, hql_fin] at hi
        rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
        obtain ⟨y, hyF, hy_eq⟩ := hmemF_fin i (by wr_omega)
        rw [hy_eq]; exact Finset.mem_image_of_mem nid hyF
      have hcard_eq : ((st F.card).2.2.take (st F.card).2.1).toFinset.card = (F.image nid).card := by
        rw [List.toFinset_card_of_nodup hnd_fin, List.length_take, hql_fin,
          Finset.card_image_of_injective F hinj, ht_eq_fin]
        exact Nat.min_eq_left hqL
      have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      rw [← List.mem_toFinset, heq_set]
      exact Finset.mem_image_of_mem nid hxF
  · intro i j hi hj x y hxi hyj hpy
    rw [← ht_eq_fin] at hi hj
    rcases hparPrev_fin j hj y hyj with ⟨hy_r, _⟩ | ⟨p, hp, i', _, hi'j, hi'_eq⟩
    · rw [hy_r, AT.tree.parent_root] at hpy; cases hpy
    · rw [hpy] at hp; cases hp
      have hii' : i = i' := by
        have h1 := List.nodup_iff_injective_getElem.mp hnd_fin
        have hi_lt' : i < ((st F.card).2.2.take (st F.card).2.1).length := by
          rw [List.length_take, hql_fin]; wr_omega
        have hi'_lt' : i' < ((st F.card).2.2.take (st F.card).2.1).length := by
          rw [List.length_take, hql_fin]; wr_omega
        have heq : ((st F.card).2.2.take (st F.card).2.1)[i]'hi_lt' =
            ((st F.card).2.2.take (st F.card).2.1)[i']'hi'_lt' := by
          rw [List.getElem_take, List.getElem_take,
            ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega), hxi, hi'_eq]
        exact congrArg Fin.val (h1 (a₁ := ⟨i, hi_lt'⟩) (a₂ := ⟨i', hi'_lt'⟩) heq)
      wr_omega

end RefGraftBfsPrefixBridge

/-! ## Section 2: Dense Vertex ID Assignment (`refGraftAssignIdsModel`) -/

section RefGraftAssignIdsBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact single-bag invariant for `refGraftAssignBagModel`. -/
lemma refGraft_assignBag_inv {n bl : ℕ} {bagRow inXL : List ℕ} {X : Finset ℕ}
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hbag_lt : ∀ j < bl, bagRow.getD j 0 < n)
    {numV0 : ℕ} {mapV0 vOf0 : List ℕ}
    (hmL : mapV0.length = n) (hcap_v : numV0 + bl ≤ vOf0.length)
    (hbi0 : (∀ id < numV0, vOf0.getD id 0 < n ∧ vOf0.getD id 0 ∉ X ∧
              mapV0.getD (vOf0.getD id 0) 0 = id + 1) ∧
            (∀ v < n, 0 < mapV0.getD v 0 →
              mapV0.getD v 0 - 1 < numV0 ∧ vOf0.getD (mapV0.getD v 0 - 1) 0 = v)) :
    ∀ k ≤ bl,
      let r := refGraftAssignBagModel bagRow inXL k numV0 mapV0 vOf0
      (∀ id < r.1, r.2.2.getD id 0 < n ∧ r.2.2.getD id 0 ∉ X ∧
        r.2.1.getD (r.2.2.getD id 0) 0 = id + 1) ∧
      (∀ v < n, 0 < r.2.1.getD v 0 →
        r.2.1.getD v 0 - 1 < r.1 ∧ r.2.2.getD (r.2.1.getD v 0 - 1) 0 = v) ∧
      (∀ v < n, 0 < r.2.1.getD v 0 ↔
        0 < mapV0.getD v 0 ∨ (v ∉ X ∧ ∃ j < k, bagRow.getD j 0 = v)) ∧
      (∀ id < numV0, r.2.2.getD id 0 = vOf0.getD id 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [refGraftAssignBagModel]
    exact ⟨hbi0.1, hbi0.2, fun v _ => by simp, fun _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
    dsimp only [refGraftAssignBagModel]
    wr_set r := refGraftAssignBagModel bagRow inXL k numV0 mapV0 vOf0
    have hprops := refGraftAssignBagModel_props bagRow inXL k numV0 mapV0 vOf0
    have hr_le : r.1 ≤ numV0 + k := hprops.1
    have hr_ge : numV0 ≤ r.1 := hprops.2.1
    wr_set v0 := bagRow.getD k 0
    have hv0_lt : v0 < n := hbag_lt k (by wr_omega)
    by_cases hcond : inXL.getD v0 0 = 0 ∧ r.2.1.getD v0 0 = 0
    · rw [ite_eq_left_iff.mpr fun h => absurd hcond h]; dsimp only
      have hv0_nX : v0 ∉ X := by
        have := hinX v0 hv0_lt; rw [hcond.1] at this; split_ifs at this with h; cases this; exact h
      have hml : r.2.1.length = n := hprops.2.2.1.trans hmL
      have hvl : r.2.2.length = vOf0.length := hprops.2.2.2
      have hr1_lt : r.1 < vOf0.length := by wr_omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro id hid
        by_cases hid_eq : id = r.1
        · subst id
          have hvget : (r.2.2.set r.1 v0).getD r.1 0 = v0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hvl]; exact hr1_lt), List.getElem_set_self]
          have hmget : (r.2.1.set v0 (r.1 + 1)).getD v0 0 = r.1 + 1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hv0_lt), List.getElem_set_self]
          rw [hvget, hmget]; exact ⟨hv0_lt, hv0_nX, rfl⟩
        · have hid' : id < r.1 := by wr_omega
          have hvget : (r.2.2.set r.1 v0).getD id 0 = r.2.2.getD id 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hvl]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hvl]; wr_omega)]
          obtain ⟨hvn, hvnX, hvm⟩ := h1 id hid'
          have hne_v : r.2.2.getD id 0 ≠ v0 := fun heq => by
            rw [heq, hcond.2] at hvm; wr_omega
          have hmget : (r.2.1.set v0 (r.1 + 1)).getD (r.2.2.getD id 0) 0 = r.2.1.getD (r.2.2.getD id 0) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hvn),
              List.getElem_set_ne (Ne.symm hne_v), ← List.getD_eq_getElem _ _ (by rw [hml]; exact hvn)]
          rw [hvget, hmget]; exact ⟨hvn, hvnX, hvm⟩
      · intro v hv hpos
        by_cases hvv0 : v = v0
        · subst v
          have hmget : (r.2.1.set v0 (r.1 + 1)).getD v0 0 = r.1 + 1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hv0_lt), List.getElem_set_self]
          rw [hmget, Nat.add_sub_cancel]
          refine ⟨by wr_omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hvl]; exact hr1_lt), List.getElem_set_self]
        · have hmget : (r.2.1.set v0 (r.1 + 1)).getD v 0 = r.2.1.getD v 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hv),
              List.getElem_set_ne (Ne.symm hvv0), ← List.getD_eq_getElem _ _ (by rw [hml]; exact hv)]
          rw [hmget] at hpos ⊢
          obtain ⟨hlt1, hvo⟩ := h2 v hv hpos
          refine ⟨by wr_omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hvl]; wr_omega),
            List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hvl]; wr_omega), hvo]
      · intro v hv
        by_cases hvv0 : v = v0
        · subst v
          have hmget : (r.2.1.set v0 (r.1 + 1)).getD v0 0 = r.1 + 1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hv0_lt), List.getElem_set_self]
          rw [hmget]
          exact ⟨fun _ => Or.inr ⟨hv0_nX, k, by wr_omega, rfl⟩, fun _ => by wr_omega⟩
        · have hmget : (r.2.1.set v0 (r.1 + 1)).getD v 0 = r.2.1.getD v 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hml]; exact hv),
              List.getElem_set_ne (Ne.symm hvv0), ← List.getD_eq_getElem _ _ (by rw [hml]; exact hv)]
          rw [hmget, h3 v hv]
          constructor
          · rintro (h | ⟨hnX, j, hj, hbj⟩); · exact Or.inl h
            · exact Or.inr ⟨hnX, j, by wr_omega, hbj⟩
          · rintro (h | ⟨hnX, j, hj, hbj⟩); · exact Or.inl h
            · have hjk : j < k := by
                by_contra hge
                have hjeq : j = k := by wr_omega
                subst j; exact hvv0 hbj.symm
              exact Or.inr ⟨hnX, j, hjk, hbj⟩
      · intro id hid
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hvl]; wr_omega),
          List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hvl]; wr_omega)]
        exact h4 id hid
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
      refine ⟨h1, h2, fun v hv => ?_, h4⟩
      rw [h3 v hv]
      constructor
      · rintro (h | ⟨hnX, j, hj, hbj⟩); · exact Or.inl h
        · exact Or.inr ⟨hnX, j, by wr_omega, hbj⟩
      · rintro (h | ⟨hnX, j, hj, hbj⟩); · exact Or.inl h
        · by_cases hjk : j < k
          · exact Or.inr ⟨hnX, j, hjk, hbj⟩
          · have hjeq : j = k := by wr_omega
            subst j
            have hvv0 : v = v0 := hbj.symm
            subst v
            have hin0 : inXL.getD v0 0 = 0 := by rw [hinX v0 hv0_lt, ite_eq_right_iff.mpr fun h => absurd h hnX]
            have hpos : 0 < r.2.1.getD v0 0 := by wr_omega
            exact (h3 v0 hv0_lt).mp hpos

omit [DecidableEq V] in
/-- Pure correctness of `refGraftAssignIdsModel` over `expOrd[0..nTot)` listing `F`:
produces a bijection `Fin numV ≃ (D.bags F \ X)` encoded in `(mapV, vertOfId)`. -/
theorem refGraft_assignIds_spec
    {AT : AnnotatedTD V} {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {n B nTot : ℕ} {expOrd blL bagFlat inXL vOf0 : List ℕ} {nid : V → ℕ}
    {F : Finset V}
    (hAT : AT.IsAnnotatedTD G VG) (hinj : Function.Injective nid)
    (hVGn : ∀ v ∈ VG, v < n)
    (hinX : ∀ v < n, inXL.getD v 0 = if v ∈ X then 1 else 0)
    (hexp : ∀ i < nTot, ∃ x ∈ F, expOrd.getD i 0 = nid x)
    (hexp_surj : ∀ x ∈ F, ∃ i < nTot, expOrd.getD i 0 = nid x)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hcap_v : nTot * B ≤ vOf0.length) :
    let r := refGraftAssignIdsModel B expOrd blL bagFlat inXL nTot (List.replicate n 0) vOf0
    r.1 ≤ nTot * B ∧ r.2.1.length = n ∧ r.2.2.length = vOf0.length ∧
    (∀ id < r.1, r.2.2.getD id 0 ∈ AT.toRootedTD.bags F \ X ∧
      r.2.2.getD id 0 < n ∧ r.2.1.getD (r.2.2.getD id 0) 0 = id + 1) ∧
    (∀ v < n, 0 < r.2.1.getD v 0 ↔ v ∈ AT.toRootedTD.bags F \ X) ∧
    (∀ v < n, 0 < r.2.1.getD v 0 →
      r.2.1.getD v 0 - 1 < r.1 ∧ r.2.2.getD (r.2.1.getD v 0 - 1) 0 = v) := by
  have hInv : ∀ k ≤ nTot,
      let r := refGraftAssignIdsModel B expOrd blL bagFlat inXL k (List.replicate n 0) vOf0
      r.1 ≤ k * B ∧ r.2.1.length = n ∧ r.2.2.length = vOf0.length ∧
      (∀ id < r.1, r.2.2.getD id 0 < n ∧ r.2.2.getD id 0 ∉ X ∧
        r.2.1.getD (r.2.2.getD id 0) 0 = id + 1) ∧
      (∀ v < n, 0 < r.2.1.getD v 0 →
        r.2.1.getD v 0 - 1 < r.1 ∧ r.2.2.getD (r.2.1.getD v 0 - 1) 0 = v) ∧
      (∀ v < n, 0 < r.2.1.getD v 0 ↔
        v ∉ X ∧ ∃ i < k, ∃ x ∈ F, expOrd.getD i 0 = nid x ∧ v ∈ AT.bag x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [refGraftAssignIdsModel], by simp [refGraftAssignIdsModel], rfl,
        fun _ h => by simp [refGraftAssignIdsModel] at h,
        fun v hv h => by
          dsimp only [refGraftAssignIdsModel] at h
          rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate] at h; wr_omega,
        fun v hv => by
          dsimp only [refGraftAssignIdsModel]
          rw [List.getD_eq_getElem _ _ (by simp; exact hv), List.getElem_replicate]
          simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hnum_le, hmL, hvL, h1, h2, h3⟩ := ih (by wr_omega)
      dsimp only [refGraftAssignIdsModel]
      wr_set r := refGraftAssignIdsModel B expOrd blL bagFlat inXL k (List.replicate n 0) vOf0
      obtain ⟨x, hxF, hx_eq⟩ := hexp k (by wr_omega)
      rw [hx_eq, (hbl x).1, hbag x]
      have hcard_le : (AT.bag x).card ≤ B := (hbl x).2
      have hrow_elem : ∀ (j : ℕ) (hj : j < (AT.bag x).card),
          (encodeBagRow B (AT.bag x)).getD j 0 = ((AT.bag x).sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj) := by
        intro j hj
        unfold encodeBagRow
        have hlen : ((AT.bag x).sort (· ≤ ·)).length = (AT.bag x).card := Finset.length_sort _
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; wr_omega),
          List.getElem_append_left (by wr_omega)]
      have hbag_lt : ∀ j < (AT.bag x).card, (encodeBagRow B (AT.bag x)).getD j 0 < n := fun j hj => by
        rw [hrow_elem j hj]
        exact hVGn _ (hAT.1.1 x ((Finset.mem_sort _).mp (List.getElem_mem _)))
      have hcap_k : r.1 + (AT.bag x).card ≤ r.2.2.length := by
        rw [hvL]
        have : (k + 1) * B ≤ nTot * B := Nat.mul_le_mul_right B hk
        have : (k + 1) * B = k * B + B := by ring
        wr_omega
      have hbag_res := refGraft_assignBag_inv hinX hbag_lt hmL hcap_k ⟨h1, h2⟩ (AT.bag x).card le_rfl
      have hbag_props := refGraftAssignBagModel_props (encodeBagRow B (AT.bag x)) inXL (AT.bag x).card r.1 r.2.1 r.2.2
      refine ⟨by have hbp1 := hbag_props.1; have hkb : (k + 1) * B = k * B + B := (by ring); wr_omega,
        hbag_props.2.2.1.trans hmL, hbag_props.2.2.2.trans hvL,
        hbag_res.1, hbag_res.2.1, fun v hv => ?_⟩
      rw [hbag_res.2.2.1 v hv, h3 v hv]
      have hex_j : (∃ j < (AT.bag x).card, (encodeBagRow B (AT.bag x)).getD j 0 = v) ↔ v ∈ AT.bag x := by
        constructor
        · rintro ⟨j, hj, rfl⟩
          rw [hrow_elem j hj]
          exact (Finset.mem_sort _).mp (List.getElem_mem _)
        · intro hvx
          have hmem : v ∈ (AT.bag x).sort (· ≤ ·) := (Finset.mem_sort _).mpr hvx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hj' : j < (AT.bag x).card := by rwa [Finset.length_sort] at hj
          exact ⟨j, hj', hrow_elem j hj'⟩
      rw [hex_j]
      constructor
      · rintro (⟨hnX, i, hi, y, hyF, hy_eq, hvy⟩ | ⟨hnX, hvx⟩)
        · exact ⟨hnX, i, by wr_omega, y, hyF, hy_eq, hvy⟩
        · exact ⟨hnX, k, by wr_omega, x, hxF, hx_eq, hvx⟩
      · rintro ⟨hnX, i, hi, y, hyF, hy_eq, hvy⟩
        by_cases hik : i < k
        · exact Or.inl ⟨hnX, i, hik, y, hyF, hy_eq, hvy⟩
        · have hieq : i = k := by wr_omega
          subst i
          have hyx : y = x := hinj (hy_eq.symm.trans hx_eq)
          exact Or.inr ⟨hnX, hyx ▸ hvy⟩
  obtain ⟨hnum_le, hmL, hvL, h1, h2, h3⟩ := hInv nTot le_rfl
  have hiff : ∀ v < n, 0 < (refGraftAssignIdsModel B expOrd blL bagFlat inXL nTot (List.replicate n 0) vOf0).2.1.getD v 0 ↔
      v ∈ AT.toRootedTD.bags F \ X := by
    intro v hv
    rw [h3 v hv, Finset.mem_sdiff, AT.toRootedTD.mem_bags_iff]
    constructor
    · rintro ⟨hnX, _, _, x, hxF, _, hvx⟩; exact ⟨⟨x, hxF, hvx⟩, hnX⟩
    · rintro ⟨⟨x, hxF, hvx⟩, hnX⟩
      obtain ⟨i, hi, hi_eq⟩ := hexp_surj x hxF
      exact ⟨hnX, i, hi, x, hxF, hi_eq, hvx⟩
  refine ⟨hnum_le, hmL, hvL, ?_, hiff, h2⟩
  intro id hid
  obtain ⟨hvn, _, hvm⟩ := h1 id hid
  exact ⟨(hiff _ hvn).mp (by wr_omega), hvn, hvm⟩

end RefGraftAssignIdsBridge

/-! ## Section 3: Edge Collection (`refGraftCollectGEdgesModel`) -/

section RefGraftCollectGEdgesBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact characterization of `refGraftEdgeRowModel` for one row `a` of a canonical bag graph. -/
lemma refGraft_edgeRow_spec {B a : ℕ} {S : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hcard : S.card ≤ B) (ha : a < S.card) {nE0 : ℕ} {eU0 eV0 : List ℕ}
    (hcapU : nE0 + (S.card - (a + 1)) ≤ eU0.length)
    (hcapV : nE0 + (S.card - (a + 1)) ≤ eV0.length) :
    let bagRow := encodeBagRow B S
    let edgeRow := encodeClAdj B (bagFinGraph S E)
    let bs := S.sort (· ≤ ·)
    ∀ j ≤ S.card - (a + 1),
      let r := refGraftEdgeRowModel B a bagRow edgeRow j nE0 eU0 eV0
      (∀ e < nE0, r.2.1.getD e 0 = eU0.getD e 0 ∧ r.2.2.getD e 0 = eV0.getD e 0) ∧
      (∀ u v, (∃ e, nE0 ≤ e ∧ e < r.1 ∧ r.2.1.getD e 0 = u ∧ r.2.2.getD e 0 = v) ↔
        ∃ b, a + 1 ≤ b ∧ b < a + 1 + j ∧
          u = bs.getD a 0 ∧ v = bs.getD b 0 ∧ s(u, v) ∈ E) := by
  intro bagRow edgeRow bs j
  have hbs_len : bs.length = S.card := Finset.length_sort _
  have hbag_get : ∀ idx < S.card, bagRow.getD idx 0 = bs.getD idx 0 := by
    intro idx hidx
    dsimp only [bagRow, encodeBagRow]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hbs_len]; wr_omega),
      List.getElem_append_left (by rw [hbs_len]; exact hidx),
      ← List.getD_eq_getElem _ _ (by rw [hbs_len]; exact hidx)]
  induction j with
  | zero =>
    intro _
    dsimp only [refGraftEdgeRowModel]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun ⟨_, h1, h2, _⟩ => by wr_omega, fun ⟨_, h1, h2, _⟩ => by wr_omega⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨hpres, hiff⟩ := ih (by wr_omega)
    dsimp only [refGraftEdgeRowModel]
    wr_set r := refGraftEdgeRowModel B a bagRow edgeRow j nE0 eU0 eV0
    have hprops := refGraftEdgeRowModel_props B a bagRow edgeRow j nE0 eU0 eV0
    have hrl : r.1 ≤ nE0 + j := hprops.1
    have hrge : nE0 ≤ r.1 := hprops.2.1
    have hlu : r.2.1.length = eU0.length := hprops.2.2.1
    have hlv : r.2.2.length = eV0.length := hprops.2.2.2
    wr_set b := a + 1 + j
    have hb_lt : b < S.card := by wr_omega
    have hedge_get : edgeRow.getD (a * B + b) 0 =
        if s(bs.getD a 0, bs.getD b 0) ∈ E then 1 else 0 := by
      dsimp only [edgeRow]
      have hcard_fg : (bagFinGraph S E).verts.card ≤ B := hcard
      rw [encodeClAdj_getD_lt hcard_fg (by exact ha) (by exact hb_lt)]
      have hne_ab : bs.getD a 0 ≠ bs.getD b 0 := by
        intro hEq
        rw [List.getD_eq_getElem _ _ (by rw [hbs_len]; exact ha),
          List.getD_eq_getElem _ _ (by rw [hbs_len]; exact hb_lt)] at hEq
        have hfin := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup S (· ≤ ·))
          (a₁ := ⟨a, by rw [hbs_len]; exact ha⟩) (a₂ := ⟨b, by rw [hbs_len]; exact hb_lt⟩) hEq
        have hval := congrArg Fin.val hfin; dsimp only at hval; wr_omega
      have ha_mem : bs.getD a 0 ∈ S := by
        rw [List.getD_eq_getElem _ _ (by rw [hbs_len]; exact ha)]
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
      have hb_mem : bs.getD b 0 ∈ S := by
        rw [List.getD_eq_getElem _ _ (by rw [hbs_len]; exact hb_lt)]
        exact (Finset.mem_sort _).mp (List.getElem_mem _)
      have hadj_iff : (bagFinGraph S E).toSimpleGraph.Adj (bs.getD a 0) (bs.getD b 0) ↔
          s(bs.getD a 0, bs.getD b 0) ∈ E := by
        constructor
        · rintro ⟨_, _, _, he⟩; exact (Finset.mem_filter.mp he).1
        · intro he
          refine ⟨hne_ab, ha_mem, hb_mem, Finset.mem_filter.mpr ⟨he, by rwa [Sym2.mk_isDiag_iff], ?_⟩⟩
          intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl; exact ha_mem; exact hb_mem
      change (if (bagFinGraph S E).toSimpleGraph.Adj (bs.getD a 0) (bs.getD b 0) then 1 else 0) = _
      by_cases hmem : s(bs.getD a 0, bs.getD b 0) ∈ E
      · rw [ite_eq_left_iff.mpr fun h => absurd (hadj_iff.mpr hmem) h,
            ite_eq_left_iff.mpr fun h => absurd hmem h]
      · rw [ite_eq_right_iff.mpr fun h => absurd (hadj_iff.mp h) hmem,
            ite_eq_right_iff.mpr fun h => absurd h hmem]
    by_cases hmem : s(bs.getD a 0, bs.getD b 0) ∈ E
    · have h1 : edgeRow.getD (a * B + b) 0 = 1 := by rw [hedge_get, ite_eq_left_iff.mpr fun h => absurd hmem h]
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; dsimp only
      have hrU : r.1 < r.2.1.length := by wr_omega
      have hrV : r.1 < r.2.2.length := by wr_omega
      refine ⟨fun e he => ?_, fun u v => ?_⟩
      · have hne : e ≠ r.1 := by wr_omega
        constructor
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlu]; wr_omega), List.getElem_set_ne hne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega)]
          exact (hpres e he).1
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlv]; wr_omega), List.getElem_set_ne hne.symm,
            ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega)]
          exact (hpres e he).2
      · constructor
        · rintro ⟨e, he0, he1, hu, hv⟩
          by_cases her : e = r.1
          · subst e
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hrU), List.getElem_set_self, hbag_get a ha] at hu
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hrV), List.getElem_set_self, hbag_get b hb_lt] at hv
            exact ⟨b, by wr_omega, by wr_omega, hu.symm, hv.symm, by rw [← hu, ← hv]; exact hmem⟩
          · have he_lt : e < r.1 := by wr_omega
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlu]; wr_omega), List.getElem_set_ne (Ne.symm her),
              ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega)] at hu
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlv]; wr_omega), List.getElem_set_ne (Ne.symm her),
              ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega)] at hv
            obtain ⟨b', hb1, hb2, hu', hv', hm'⟩ := (hiff u v).mp ⟨e, he0, he_lt, hu, hv⟩
            exact ⟨b', hb1, by wr_omega, hu', hv', hm'⟩
        · rintro ⟨b', hb1, hb2, hu, hv, hm'⟩
          by_cases hbb : b' = b
          · subst b'
            refine ⟨r.1, hrge, by wr_omega, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hrU), List.getElem_set_self, hbag_get a ha, hu]
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hrV), List.getElem_set_self, hbag_get b hb_lt, hv]
          · obtain ⟨e, he0, he1, hu', hv'⟩ := (hiff u v).mpr ⟨b', hb1, by wr_omega, hu, hv, hm'⟩
            refine ⟨e, he0, by wr_omega, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlu]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega), hu']
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlv]; wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega), hv']
    · have h0 : edgeRow.getD (a * B + b) 0 ≠ 1 := by
        rw [hedge_get, ite_eq_right_iff.mpr fun h => absurd h hmem]; wr_omega
      rw [ite_eq_right_iff.mpr fun h => absurd h h0]
      refine ⟨hpres, fun u v => ?_⟩
      rw [hiff u v]
      constructor
      · rintro ⟨b', hb1, hb2, hu, hv, hm'⟩; exact ⟨b', hb1, by wr_omega, hu, hv, hm'⟩
      · rintro ⟨b', hb1, hb2, hu, hv, hm'⟩
        by_cases hbb : b' = b
        · subst b'; rw [hu, hv] at hm'; exact absurd hm' hmem
        · exact ⟨b', hb1, by wr_omega, hu, hv, hm'⟩

/-- Exact characterization of `refGraftCollectGEdgesModel`: collects every `(u, v)` with
`u < v` and `∃ x ∈ F, s(u, v) ∈ AT.edges x`. -/
theorem refGraft_collectGEdges_spec
    {AT : AnnotatedTD V} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {B nTot : ℕ} {expOrd blL bagFlat edgesFlat eU0 eV0 : List ℕ} {nid : V → ℕ}
    {F : Finset V}
    (hAT : AT.IsAnnotatedTD G VG) (hinj : Function.Injective nid)
    (hexp : ∀ i < nTot, ∃ x ∈ F, expOrd.getD i 0 = nid x)
    (hexp_surj : ∀ x ∈ F, ∃ i < nTot, expOrd.getD i 0 = nid x)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hedges : ∀ x : V, flatRow edgesFlat (B * B) (nid x) =
      encodeClAdj B (bagFinGraph (AT.bag x) (AT.edges x)))
    (hcapU : nTot * (B * B) ≤ eU0.length) (hcapV : nTot * (B * B) ≤ eV0.length) :
    let r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat nTot eU0 eV0
    r.1 ≤ nTot * (B * B) ∧ r.2.1.length = eU0.length ∧ r.2.2.length = eV0.length ∧
    (∀ u v, (∃ e < r.1, r.2.1.getD e 0 = u ∧ r.2.2.getD e 0 = v) ↔
      u < v ∧ ∃ x ∈ F, s(u, v) ∈ AT.edges x) := by
  have hbag_spec : ∀ (x : V) (nE0 : ℕ) (u0 v0 : List ℕ),
      nE0 + B * B ≤ u0.length → nE0 + B * B ≤ v0.length →
      let r := refGraftBagEdgesModel B (AT.bag x).card
        (encodeBagRow B (AT.bag x)) (encodeClAdj B (bagFinGraph (AT.bag x) (AT.edges x)))
        (AT.bag x).card nE0 u0 v0
      r.1 ≤ nE0 + B * B ∧ nE0 ≤ r.1 ∧ r.2.1.length = u0.length ∧ r.2.2.length = v0.length ∧
      (∀ e < nE0, r.2.1.getD e 0 = u0.getD e 0 ∧ r.2.2.getD e 0 = v0.getD e 0) ∧
      (∀ u v, (∃ e, nE0 ≤ e ∧ e < r.1 ∧ r.2.1.getD e 0 = u ∧ r.2.2.getD e 0 = v) ↔
        u < v ∧ s(u, v) ∈ AT.edges x) := by
    intro x nE0 u0 v0 hu0 hv0
    wr_set S := AT.bag x
    wr_set E := AT.edges x
    wr_set bs := S.sort (· ≤ ·)
    have hcard : S.card ≤ B := (hbl x).2
    have hbs_len : bs.length = S.card := Finset.length_sort _
    have hbs_lt : ∀ i j (hi : i < S.card) (hj : j < S.card),
        i < j → bs.getD i 0 < bs.getD j 0 := by
      intro i j hi hj hij
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      have hpw := Finset.pairwise_sort S (· ≤ ·)
      have hnd := Finset.sort_nodup S (· ≤ ·)
      have hle : bs[i]'(by wr_omega) ≤ bs[j]'(by wr_omega) := List.pairwise_iff_getElem.mp hpw i j _ _ hij
      have hne : bs[i]'(by rw [hbs_len]; exact hi) ≠ bs[j]'(by rw [hbs_len]; exact hj) := fun h => by
        have hfin := List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨i, by rw [hbs_len]; exact hi⟩) (a₂ := ⟨j, by rw [hbs_len]; exact hj⟩) h
        have hval := congrArg Fin.val hfin; dsimp only at hval; wr_omega
      wr_omega
    have hsub : ∀ k ≤ S.card,
        let r := refGraftBagEdgesModel B S.card
          (encodeBagRow B S) (encodeClAdj B (bagFinGraph S E)) k nE0 u0 v0
        r.1 ≤ nE0 + k * S.card ∧ nE0 ≤ r.1 ∧ r.2.1.length = u0.length ∧ r.2.2.length = v0.length ∧
        (∀ e < nE0, r.2.1.getD e 0 = u0.getD e 0 ∧ r.2.2.getD e 0 = v0.getD e 0) ∧
        (∀ u v, (∃ e, nE0 ≤ e ∧ e < r.1 ∧ r.2.1.getD e 0 = u ∧ r.2.2.getD e 0 = v) ↔
          ∃ a b, a < k ∧ a < b ∧ b < S.card ∧ u = bs.getD a 0 ∧ v = bs.getD b 0 ∧ s(u, v) ∈ E) := by
      intro k; induction k with
      | zero =>
        intro _
        refine ⟨by simp [refGraftBagEdgesModel], le_rfl, rfl, rfl,
          fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨fun ⟨_, h1, h2, _⟩ => by dsimp [refGraftBagEdgesModel] at h2; wr_omega,
            fun ⟨_, _, h, _⟩ => by wr_omega⟩⟩
      | succ k ih =>
        intro hk
        obtain ⟨hr_le, hr_ge, hlu, hlv, hpres, hiff⟩ := ih (by wr_omega)
        dsimp only [refGraftBagEdgesModel]
        wr_set r := refGraftBagEdgesModel B S.card (encodeBagRow B S) (encodeClAdj B (bagFinGraph S E)) k nE0 u0 v0
        have hSS : S.card * S.card ≤ B * B := Nat.mul_le_mul hcard hcard
        have hrow_capU : r.1 + (S.card - (k + 1)) ≤ r.2.1.length := by
          have : (k + 1) * S.card ≤ S.card * S.card := Nat.mul_le_mul_right S.card hk
          have : (k + 1) * S.card = k * S.card + S.card := by ring
          wr_omega
        have hrow_capV : r.1 + (S.card - (k + 1)) ≤ r.2.2.length := by
          have : (k + 1) * S.card ≤ S.card * S.card := Nat.mul_le_mul_right S.card hk
          have : (k + 1) * S.card = k * S.card + S.card := by ring
          wr_omega
        have hrow_props := refGraftEdgeRowModel_props B k (encodeBagRow B S)
          (encodeClAdj B (bagFinGraph S E)) (S.card - (k + 1)) r.1 r.2.1 r.2.2
        have hrow_sp := refGraft_edgeRow_spec (E := E) hcard (by wr_omega) hrow_capU hrow_capV
          (S.card - (k + 1)) le_rfl
        refine ⟨by have hrp1 := hrow_props.1; have hks : (k + 1) * S.card = k * S.card + S.card := (by ring); wr_omega,
          by have hrp2 := hrow_props.2.1; wr_omega, hrow_props.2.2.1.trans hlu, hrow_props.2.2.2.trans hlv, ?_, ?_⟩
        · intro e he
          have h1 := hrow_sp.1 e (by wr_omega)
          exact ⟨h1.1.trans (hpres e he).1, h1.2.trans (hpres e he).2⟩
        · intro u v; constructor
          · rintro ⟨e, he0, he1, hu, hv⟩
            by_cases her : e < r.1
            · have h1 := hrow_sp.1 e her
              rw [h1.1] at hu; rw [h1.2] at hv
              obtain ⟨a, b, ha, hab, hb, hu', hv', hm⟩ := (hiff u v).mp ⟨e, he0, her, hu, hv⟩
              exact ⟨a, b, by wr_omega, hab, hb, hu', hv', hm⟩
            · obtain ⟨b, hb1, hb2, hu', hv', hm⟩ := (hrow_sp.2 u v).mp ⟨e, by wr_omega, he1, hu, hv⟩
              exact ⟨k, b, by wr_omega, by wr_omega, by wr_omega, hu', hv', hm⟩
          · rintro ⟨a, b, ha, hab, hb, hu, hv, hm⟩
            by_cases hak : a < k
            · obtain ⟨e, he0, he1, hu', hv'⟩ := (hiff u v).mpr ⟨a, b, hak, hab, hb, hu, hv, hm⟩
              have h1 := hrow_sp.1 e he1
              exact ⟨e, he0, by wr_omega, h1.1.trans hu', h1.2.trans hv'⟩
            · have haeq : a = k := by wr_omega
              subst a
              obtain ⟨e, he0, he1, hu', hv'⟩ := (hrow_sp.2 u v).mpr ⟨b, by wr_omega, by wr_omega, hu, hv, hm⟩
              exact ⟨e, by wr_omega, he1, hu', hv'⟩
    obtain ⟨hr_le, hr_ge, hlu, hlv, hpres, hiff⟩ := hsub S.card le_rfl
    have hSS : S.card * S.card ≤ B * B := Nat.mul_le_mul hcard hcard
    refine ⟨by wr_omega, hr_ge, hlu, hlv, hpres, fun u v => ?_⟩
    rw [hiff u v]; constructor
    · rintro ⟨a, b, ha, hab, hb, rfl, rfl, hm⟩
      exact ⟨hbs_lt a b ha hb hab, hm⟩
    · rintro ⟨huv, hm⟩
      obtain ⟨u', hu'V, v', hv'V, _, _, hadj, heq, hte⟩ := (hAT.2 x s(u, v)).mp hm
      have hts := AT.toRootedTD.topEdgeNode_spec hAT.1 hu'V hv'V hadj
      rw [hte] at hts
      have huS : u ∈ S := by
        have : u ∈ s(u', v') := by rw [← heq]; simp
        rcases Sym2.mem_iff.mp this with rfl | rfl; exact hts.1.1; exact hts.1.2
      have hvS : v ∈ S := by
        have : v ∈ s(u', v') := by rw [← heq]; simp
        rcases Sym2.mem_iff.mp this with rfl | rfl; exact hts.1.1; exact hts.1.2
      obtain ⟨a, ha, hau⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr huS)
      obtain ⟨b, hb, hbv⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hvS)
      have ha' : a < S.card := by rwa [hbs_len] at ha
      have hb' : b < S.card := by rwa [hbs_len] at hb
      have hau_d : bs.getD a 0 = u := by rw [List.getD_eq_getElem _ _ ha]; exact hau
      have hbv_d : bs.getD b 0 = v := by rw [List.getD_eq_getElem _ _ hb]; exact hbv
      have hab : a < b := by
        by_contra hge
        by_cases heq_ab : a = b
        · subst heq_ab; rw [hau_d] at hbv_d; wr_omega
        · have := hbs_lt b a hb' ha' (by wr_omega)
          rw [hau_d, hbv_d] at this; wr_omega
      exact ⟨a, b, ha', hab, hb', hau_d.symm, hbv_d.symm, hm⟩
  have hOuter : ∀ k ≤ nTot,
      let r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat k eU0 eV0
      r.1 ≤ k * (B * B) ∧ r.2.1.length = eU0.length ∧ r.2.2.length = eV0.length ∧
      (∀ u v, (∃ e < r.1, r.2.1.getD e 0 = u ∧ r.2.2.getD e 0 = v) ↔
        u < v ∧ ∃ i < k, ∃ x ∈ F, expOrd.getD i 0 = nid x ∧ s(u, v) ∈ AT.edges x) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨by simp [refGraftCollectGEdgesModel], rfl, rfl,
        fun _ _ => ⟨fun ⟨_, h, _⟩ => by simp [refGraftCollectGEdgesModel] at h,
          fun ⟨_, _, h, _⟩ => by wr_omega⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hr_le, hlu, hlv, hiff⟩ := ih (by wr_omega)
      dsimp only [refGraftCollectGEdgesModel]
      wr_set r := refGraftCollectGEdgesModel B expOrd blL bagFlat edgesFlat k eU0 eV0
      obtain ⟨x, hxF, hx_eq⟩ := hexp k (by wr_omega)
      rw [hx_eq, (hbl x).1, hbag x, hedges x]
      have hk1_le : (k + 1) * (B * B) ≤ nTot * (B * B) := Nat.mul_le_mul_right _ hk
      have hk1_eq : (k + 1) * (B * B) = k * (B * B) + B * B := by ring
      obtain ⟨hb_le, hb_ge, hbu, hbv, hpres, hbiff⟩ :=
        hbag_spec x r.1 r.2.1 r.2.2 (by wr_omega) (by wr_omega)
      refine ⟨by wr_omega, hbu.trans hlu, hbv.trans hlv, fun u v => ?_⟩
      constructor
      · rintro ⟨e, he, hu, hv⟩
        by_cases her : e < r.1
        · have h1 := hpres e her
          rw [h1.1] at hu; rw [h1.2] at hv
          obtain ⟨huv, i, hi, y, hyF, hy_eq, hm⟩ := (hiff u v).mp ⟨e, her, hu, hv⟩
          exact ⟨huv, i, by wr_omega, y, hyF, hy_eq, hm⟩
        · obtain ⟨huv, hm⟩ := (hbiff u v).mp ⟨e, by wr_omega, he, hu, hv⟩
          exact ⟨huv, k, by wr_omega, x, hxF, hx_eq, hm⟩
      · rintro ⟨huv, i, hi, y, hyF, hy_eq, hm⟩
        by_cases hik : i < k
        · obtain ⟨e, he, hu, hv⟩ := (hiff u v).mpr ⟨huv, i, hik, y, hyF, hy_eq, hm⟩
          have h1 := hpres e he
          exact ⟨e, by wr_omega, h1.1.trans hu, h1.2.trans hv⟩
        · have hieq : i = k := by wr_omega
          subst i
          have hyx : y = x := hinj (hy_eq.symm.trans hx_eq)
          obtain ⟨e, he0, he1, hu, hv⟩ := (hbiff u v).mpr ⟨huv, hyx ▸ hm⟩
          exact ⟨e, he1, hu, hv⟩
  obtain ⟨hr_le, hlu, hlv, hiff⟩ := hOuter nTot le_rfl
  refine ⟨hr_le, hlu, hlv, fun u v => ?_⟩
  rw [hiff u v]; constructor
  · rintro ⟨huv, _, _, x, hxF, _, hm⟩; exact ⟨huv, x, hxF, hm⟩
  · rintro ⟨huv, x, hxF, hm⟩
    obtain ⟨i, hi, hi_eq⟩ := hexp_surj x hxF
    exact ⟨huv, i, hi, x, hxF, hi_eq, hm⟩

end RefGraftCollectGEdgesBridge

/-! ## Section 4: `H - X` Edge Emission (`refGraftEmitHxEdgesModel`, `refGraftAddBlkEdgesModel`) -/

section RefGraftHxGraphBridge

/-- Exact characterization of `refGraftSortedInterList` on two strictly increasing lists. -/
lemma refGraftSortedInterList_mem {a b : List ℕ}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (x : ℕ) :
    x ∈ refGraftSortedInterList a b ↔ x ∈ a ∧ x ∈ b := by
  induction a generalizing b with
  | nil => simp [refGraftSortedInterList]
  | cons u us ihu =>
    induction b with
    | nil => simp [refGraftSortedInterList]
    | cons v vs ihv =>
      have ⟨hu_lt, hus⟩ := List.pairwise_cons.mp ha
      have ⟨hv_lt, hvs⟩ := List.pairwise_cons.mp hb
      unfold refGraftSortedInterList
      split_ifs with h1 h2
      · subst h1
        simp only [List.mem_cons, ihu hus hvs]
        constructor
        · rintro (rfl | ⟨h1, h2⟩); · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr h1, Or.inr h2⟩
        · rintro ⟨hx | h1, hy | h2⟩
          · exact Or.inl hx
          · exact Or.inl hx
          · exact Or.inl hy
          · exact Or.inr ⟨h1, h2⟩
      · rw [ihu hus hb]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨hx | h1, hy | h2⟩
          · wr_omega
          · exfalso; rw [hx] at h2; have := hv_lt u h2; wr_omega
          · exact ⟨h1, Or.inl hy⟩
          · exact ⟨h1, Or.inr h2⟩
      · rw [ihv hvs]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        · rintro ⟨hx | h1, hy | h2⟩
          · wr_omega
          · exact ⟨Or.inl hx, h2⟩
          · exfalso; rw [hy] at h1; have := hu_lt v h1; wr_omega
          · exact ⟨Or.inr h1, h2⟩

/-- Exact characterization of `refGraftEmitHxEdgesModel`: emits `(iu, iv)` and `(iv, iu)` for
every collected edge with both endpoints mapped (`mapV > 0`). -/
lemma refGraft_emitHxEdges_spec {edgeU edgeV mapV hxU0 hxV0 : List ℕ} {nEdges : ℕ}
    (hcapU : 2 * nEdges ≤ hxU0.length) (hcapV : 2 * nEdges ≤ hxV0.length) :
    let r := refGraftEmitHxEdgesModel edgeU edgeV mapV nEdges hxU0 hxV0
    r.1 ≤ 2 * nEdges ∧ r.2.1.length = hxU0.length ∧ r.2.2.length = hxV0.length ∧
    (∀ a b, (∃ k < r.1, r.2.1.getD k 0 = a ∧ r.2.2.getD k 0 = b) ↔
      ∃ e < nEdges,
        let mu := mapV.getD (edgeU.getD e 0) 0
        let mv := mapV.getD (edgeV.getD e 0) 0
        0 < mu ∧ 0 < mv ∧ ((a = mu - 1 ∧ b = mv - 1) ∨ (a = mv - 1 ∧ b = mu - 1))) := by
  have hInv : ∀ m ≤ nEdges,
      let r := refGraftEmitHxEdgesModel edgeU edgeV mapV m hxU0 hxV0
      r.1 ≤ 2 * m ∧ r.2.1.length = hxU0.length ∧ r.2.2.length = hxV0.length ∧
      (∀ a b, (∃ k < r.1, r.2.1.getD k 0 = a ∧ r.2.2.getD k 0 = b) ↔
        ∃ e < m,
          let mu := mapV.getD (edgeU.getD e 0) 0
          let mv := mapV.getD (edgeV.getD e 0) 0
          0 < mu ∧ 0 < mv ∧ ((a = mu - 1 ∧ b = mv - 1) ∨ (a = mv - 1 ∧ b = mu - 1))) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨by simp [refGraftEmitHxEdgesModel], rfl, rfl,
        fun _ _ => ⟨fun ⟨_, h, _⟩ => by simp [refGraftEmitHxEdgesModel] at h, fun ⟨_, h, _⟩ => by wr_omega⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨hr_le, hlu, hlv, hiff⟩ := ih (by wr_omega)
      dsimp only [refGraftEmitHxEdgesModel]
      wr_set r := refGraftEmitHxEdgesModel edgeU edgeV mapV m hxU0 hxV0
      wr_set mu := mapV.getD (edgeU.getD m 0) 0
      wr_set mv := mapV.getD (edgeV.getD m 0) 0
      by_cases hc : 0 < mu ∧ 0 < mv
      · rw [ite_eq_left_iff.mpr fun h => absurd hc h]; dsimp only
        refine ⟨by wr_omega, by simp [hlu], by simp [hlv], fun a b => ?_⟩
        constructor
        · rintro ⟨k, hk, ha, hb⟩
          by_cases hk1 : k = r.1
          · subst k
            rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega),
              List.getElem_set_ne (by wr_omega), List.getElem_set_self] at ha
            rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega),
              List.getElem_set_ne (by wr_omega), List.getElem_set_self] at hb
            exact ⟨m, by wr_omega, hc.1, hc.2, Or.inl ⟨ha.symm, hb.symm⟩⟩
          · by_cases hk2 : k = r.1 + 1
            · subst k
              rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega), List.getElem_set_self] at ha
              rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega), List.getElem_set_self] at hb
              exact ⟨m, by wr_omega, hc.1, hc.2, Or.inr ⟨ha.symm, hb.symm⟩⟩
            · have hk_lt : k < r.1 := by wr_omega
              rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by wr_omega)] at ha
              rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by wr_omega)] at hb
              obtain ⟨e, he, hmu, hmv, hor⟩ := (hiff a b).mp ⟨k, hk_lt, ha, hb⟩
              exact ⟨e, by wr_omega, hmu, hmv, hor⟩
        · rintro ⟨e, he, hmu, hmv, hor⟩
          by_cases hem : e < m
          · obtain ⟨k, hk, ha, hb⟩ := (hiff a b).mpr ⟨e, hem, hmu, hmv, hor⟩
            refine ⟨k, by wr_omega, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by wr_omega), ha]
            · rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by wr_omega), hb]
          · have heq : e = m := by wr_omega
            subst e
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨r.1, by wr_omega, ?_, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega),
                  List.getElem_set_ne (by wr_omega), List.getElem_set_self]
              · rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega),
                  List.getElem_set_ne (by wr_omega), List.getElem_set_self]
            · refine ⟨r.1 + 1, by wr_omega, ?_, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp [hlu]; wr_omega), List.getElem_set_self]
              · rw [List.getD_eq_getElem _ _ (by simp [hlv]; wr_omega), List.getElem_set_self]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hc]
        refine ⟨by wr_omega, hlu, hlv, fun a b => ?_⟩
        rw [hiff a b]; constructor
        · rintro ⟨e, he, hmu, hmv, hor⟩; exact ⟨e, by wr_omega, hmu, hmv, hor⟩
        · rintro ⟨e, he, hmu, hmv, hor⟩
          by_cases hem : e < m
          · exact ⟨e, hem, hmu, hmv, hor⟩
          · have heq : e = m := by wr_omega
            subst e; exact absurd ⟨hmu, hmv⟩ hc
  exact hInv nEdges le_rfl

/-- Exact characterization of `refGraftEmitBlkAdhModel` for one blockage. -/
lemma refGraft_emitBlkAdh_spec {adhBuf mapV hxU0 hxV0 : List ℕ} {blkNode nHx0 : ℕ}
    (hcapU : nHx0 + 2 * adhBuf.length ≤ hxU0.length)
    (hcapV : nHx0 + 2 * adhBuf.length ≤ hxV0.length) :
    ∀ j ≤ adhBuf.length,
      let r := refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx0 hxU0 hxV0
      (∀ k < nHx0, r.2.1.getD k 0 = hxU0.getD k 0 ∧ r.2.2.getD k 0 = hxV0.getD k 0) ∧
      (∀ a b, (∃ k, nHx0 ≤ k ∧ k < r.1 ∧ r.2.1.getD k 0 = a ∧ r.2.2.getD k 0 = b) ↔
        ∃ i < j,
          let mv := mapV.getD (adhBuf.getD i 0) 0
          0 < mv ∧ ((a = blkNode ∧ b = mv - 1) ∨ (a = mv - 1 ∧ b = blkNode))) := by
  intro j; induction j with
  | zero =>
    intro _
    dsimp only [refGraftEmitBlkAdhModel]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => ⟨fun ⟨_, h1, h2, _⟩ => by wr_omega, fun ⟨_, h, _⟩ => by wr_omega⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨hpres, hiff⟩ := ih (by wr_omega)
    dsimp only [refGraftEmitBlkAdhModel]
    wr_set r := refGraftEmitBlkAdhModel adhBuf mapV blkNode j nHx0 hxU0 hxV0
    have hprops := refGraftEmitBlkAdhModel_props adhBuf mapV blkNode j nHx0 hxU0 hxV0
    have hrl : r.1 ≤ nHx0 + 2 * j := hprops.1
    have hrge : nHx0 ≤ r.1 := hprops.2.1
    have hlu : r.2.1.length = hxU0.length := hprops.2.2.1
    have hlv : r.2.2.length = hxV0.length := hprops.2.2.2
    wr_set mv := mapV.getD (adhBuf.getD j 0) 0
    by_cases hpos : 0 < mv
    · rw [ite_eq_left_iff.mpr fun h => absurd hpos h]; dsimp only
      refine ⟨fun k hk => ?_, fun a b => ?_⟩
      · constructor
        · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega),
            List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega)]
          exact (hpres k hk).1
        · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega),
            List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega)]
          exact (hpres k hk).2
      · constructor
        · rintro ⟨k, hk0, hk1, ha, hb⟩
          by_cases hkr : k = r.1
          · subst k
            rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega),
              List.getElem_set_ne (by wr_omega), List.getElem_set_self] at ha
            rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega),
              List.getElem_set_ne (by wr_omega), List.getElem_set_self] at hb
            exact ⟨j, by wr_omega, hpos, Or.inl ⟨ha.symm, hb.symm⟩⟩
          · by_cases hkr1 : k = r.1 + 1
            · subst k
              rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega), List.getElem_set_self] at ha
              rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega), List.getElem_set_self] at hb
              exact ⟨j, by wr_omega, hpos, Or.inr ⟨ha.symm, hb.symm⟩⟩
            · have hk_lt : k < r.1 := by wr_omega
              rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega)] at ha
              rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega)] at hb
              obtain ⟨i, hi, hmv, hor⟩ := (hiff a b).mp ⟨k, hk0, hk_lt, ha, hb⟩
              exact ⟨i, by wr_omega, hmv, hor⟩
        · rintro ⟨i, hi, hmv, hor⟩
          by_cases hij : i < j
          · obtain ⟨k, hk0, hk1, ha, hb⟩ := (hiff a b).mpr ⟨i, hij, hmv, hor⟩
            refine ⟨k, hk0, by wr_omega, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlu]; wr_omega), ha]
            · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega),
                List.getElem_set_ne (by wr_omega), List.getElem_set_ne (by wr_omega),
                ← List.getD_eq_getElem _ _ (by rw [hlv]; wr_omega), hb]
          · have hieq : i = j := by wr_omega
            subst i
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨r.1, hrge, by wr_omega, ?_, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega),
                  List.getElem_set_ne (by wr_omega), List.getElem_set_self]
              · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega),
                  List.getElem_set_ne (by wr_omega), List.getElem_set_self]
            · refine ⟨r.1 + 1, by wr_omega, by wr_omega, ?_, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlu]; wr_omega), List.getElem_set_self]
              · rw [List.getD_eq_getElem _ _ (by simp [List.length_set, hlv]; wr_omega), List.getElem_set_self]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hpos]
      refine ⟨hpres, fun a b => ?_⟩
      rw [hiff a b]; constructor
      · rintro ⟨i, hi, hmv, hor⟩; exact ⟨i, by wr_omega, hmv, hor⟩
      · rintro ⟨i, hi, hmv, hor⟩
        by_cases hij : i < j
        · exact ⟨i, hij, hmv, hor⟩
        · have hieq : i = j := by wr_omega
          subst i; exact absurd hmv hpos

/-- Exact characterization of `refGraftAddBlkEdgesModel`: sets `inBlk[blk[bIdx]] = bIdx + 1`
(for nodup `blk[0..nBlk)`) and appends all blockage-adhesion edges `(numV + bIdx, mapV[v] - 1)`
and `(mapV[v] - 1, numV + bIdx)` for `v ∈ D.adhesion b` with `mapV[v] > 0`. -/
lemma refGraft_addBlkEdges_spec {V : Type*} [Fintype V] [DecidableEq V]
    {AT : AnnotatedTD V} {B numV nBlk cap nHx0 : ℕ}
    {blkL parL blL bagFlat mapV inBlk0 hxU0 hxV0 : List ℕ} {nid : V → ℕ}
    (hinj : Function.Injective nid) (hlt : ∀ x : V, nid x < cap)
    (hinBlk0 : inBlk0 = List.replicate cap 0)
    (hblk_nd : (blkL.take nBlk).Nodup)
    (hblk_len : nBlk ≤ blkL.length)
    (hblk_inV : ∀ bIdx < nBlk, ∃ b : V, blkL.getD bIdx 0 = nid b ∧ AT.tree.parent b ≠ none)
    (hpar : ∀ x : V, match AT.tree.parent x with
      | none => parL.getD (nid x) cap = cap
      | some p => parL.getD (nid x) cap = nid p)
    (hbl : ∀ x : V, blL.getD (nid x) 0 = (AT.bag x).card ∧ (AT.bag x).card ≤ B)
    (hbag : ∀ x : V, flatRow bagFlat B (nid x) = encodeBagRow B (AT.bag x))
    (hcapU : nHx0 + 2 * nBlk * B ≤ hxU0.length)
    (hcapV : nHx0 + 2 * nBlk * B ≤ hxV0.length) :
    let r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV nBlk nHx0 inBlk0 hxU0 hxV0
    r.1 ≤ nHx0 + 2 * nBlk * B ∧ nHx0 ≤ r.1 ∧
    r.2.1.length = cap ∧ r.2.2.1.length = hxU0.length ∧ r.2.2.2.length = hxV0.length ∧
    (∀ s < cap,
      (∀ bIdx < nBlk, blkL.getD bIdx 0 ≠ s) → r.2.1.getD s 0 = 0) ∧
    (∀ bIdx < nBlk, r.2.1.getD (blkL.getD bIdx 0) 0 = bIdx + 1) ∧
    (∀ k < nHx0, r.2.2.1.getD k 0 = hxU0.getD k 0 ∧ r.2.2.2.getD k 0 = hxV0.getD k 0) ∧
    (∀ a b, (∃ k, nHx0 ≤ k ∧ k < r.1 ∧ r.2.2.1.getD k 0 = a ∧ r.2.2.2.getD k 0 = b) ↔
      ∃ bIdx < nBlk, ∃ blkV : V, blkL.getD bIdx 0 = nid blkV ∧
        ∃ v ∈ AT.toRootedTD.adhesion blkV,
          0 < mapV.getD v 0 ∧
          ((a = numV + bIdx ∧ b = mapV.getD v 0 - 1) ∨
           (a = mapV.getD v 0 - 1 ∧ b = numV + bIdx))) := by
  have hInv : ∀ m ≤ nBlk,
      let r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV m nHx0 inBlk0 hxU0 hxV0
      r.1 ≤ nHx0 + 2 * m * B ∧ nHx0 ≤ r.1 ∧
      r.2.1.length = cap ∧ r.2.2.1.length = hxU0.length ∧ r.2.2.2.length = hxV0.length ∧
      (∀ s < cap, (∀ bIdx < m, blkL.getD bIdx 0 ≠ s) → r.2.1.getD s 0 = 0) ∧
      (∀ bIdx < m, r.2.1.getD (blkL.getD bIdx 0) 0 = bIdx + 1) ∧
      (∀ k < nHx0, r.2.2.1.getD k 0 = hxU0.getD k 0 ∧ r.2.2.2.getD k 0 = hxV0.getD k 0) ∧
      (∀ a b, (∃ k, nHx0 ≤ k ∧ k < r.1 ∧ r.2.2.1.getD k 0 = a ∧ r.2.2.2.getD k 0 = b) ↔
        ∃ bIdx < m, ∃ blkV : V, blkL.getD bIdx 0 = nid blkV ∧
          ∃ v ∈ AT.toRootedTD.adhesion blkV,
            0 < mapV.getD v 0 ∧
            ((a = numV + bIdx ∧ b = mapV.getD v 0 - 1) ∨
             (a = mapV.getD v 0 - 1 ∧ b = numV + bIdx))) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨by simp [refGraftAddBlkEdgesModel], le_rfl,
        by simp [refGraftAddBlkEdgesModel, hinBlk0], rfl, rfl,
        fun s hs _ => by
          dsimp only [refGraftAddBlkEdgesModel]; rw [hinBlk0]
          rw [List.getD_eq_getElem _ _ (by simp; exact hs), List.getElem_replicate],
        fun _ h => by wr_omega, fun _ _ => ⟨rfl, rfl⟩,
        fun _ _ => ⟨fun ⟨_, h1, h2, _⟩ => by dsimp only [refGraftAddBlkEdgesModel] at h2; wr_omega,
          fun ⟨_, h, _⟩ => by wr_omega⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨hr_le, hr_ge, hinL, hlu, hlv, hzero, hset, hpres, hiff⟩ := ih (by wr_omega)
      dsimp only [refGraftAddBlkEdgesModel]
      wr_set r := refGraftAddBlkEdgesModel B numV blkL parL blL bagFlat mapV m nHx0 inBlk0 hxU0 hxV0
      obtain ⟨blkV, hblk_eq, hblk_pne⟩ := hblk_inV m (by wr_omega)
      cases hp : AT.tree.parent blkV with
      | none => exact absurd hp hblk_pne
      | some parV =>
        have hpar_get : parL.getD (nid blkV) 0 = nid parV := by
          have h1 := hpar blkV; rw [hp] at h1
          have hlt_b : nid blkV < parL.length := by
            by_contra hge
            have : parL.getD (nid blkV) cap = cap := List.getD_eq_default _ _ (by wr_omega)
            rw [this] at h1; have := hlt parV; wr_omega
          rw [List.getD_eq_getElem _ _ hlt_b] at h1 ⊢; exact h1
        have hbagB_eq : (flatRow bagFlat B (nid blkV)).take (blL.getD (nid blkV) 0) =
            (AT.bag blkV).sort (· ≤ ·) := by
          rw [hbag blkV, (hbl blkV).1, encodeBagRow, List.take_left' (Finset.length_sort _)]
        have hbagP_eq : (flatRow bagFlat B (nid parV)).take (blL.getD (nid parV) 0) =
            (AT.bag parV).sort (· ≤ ·) := by
          rw [hbag parV, (hbl parV).1, encodeBagRow, List.take_left' (Finset.length_sort _)]
        wr_set adh := refGraftSortedInterList ((AT.bag blkV).sort (· ≤ ·)) ((AT.bag parV).sort (· ≤ ·))
        have hpw_sort : ∀ (S : Finset ℕ), (S.sort (· ≤ ·)).Pairwise (· < ·) := fun S => by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij
          have hne : (S.sort (· ≤ ·))[i]'hi ≠ (S.sort (· ≤ ·))[j]'hj := fun h => by
            have hfin := List.nodup_iff_injective_getElem.mp (Finset.sort_nodup S (· ≤ ·))
              (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
            have hval := congrArg Fin.val hfin; dsimp only at hval; wr_omega
          wr_omega
        have hadh_mem : ∀ v, v ∈ adh ↔ v ∈ AT.toRootedTD.adhesion blkV := fun v => by
          rw [refGraftSortedInterList_mem (hpw_sort _) (hpw_sort _), Finset.mem_sort, Finset.mem_sort]
          unfold RootedTD.adhesion; rw [hp, Finset.mem_inter]
        have hadh_len : adh.length ≤ B := by
          have h1 : adh.length ≤ ((AT.bag blkV).sort (· ≤ ·)).length := by
            clear * -
            suffices ∀ (a b : List ℕ), (refGraftSortedInterList a b).length ≤ a.length from this _ _
            intro a; induction a with
            | nil => intro _; simp [refGraftSortedInterList]
            | cons x xs ihx =>
              intro b; induction b with
              | nil => simp [refGraftSortedInterList]
              | cons y ys ihy =>
                unfold refGraftSortedInterList; split_ifs
                · simp only [List.length_cons]; have := ihx ys; wr_omega
                · simp only [List.length_cons]; have := ihx (y :: ys); wr_omega
                · exact ihy
          rw [Finset.length_sort] at h1; exact le_trans h1 (hbl blkV).2
        have hstep_capU : r.1 + 2 * adh.length ≤ r.2.2.1.length := by
          have : 2 * (m + 1) * B ≤ 2 * nBlk * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hm)
          have : 2 * (m + 1) * B = 2 * m * B + 2 * B := by ring
          wr_omega
        have hstep_capV : r.1 + 2 * adh.length ≤ r.2.2.2.length := by
          have : 2 * (m + 1) * B ≤ 2 * nBlk * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hm)
          have : 2 * (m + 1) * B = 2 * m * B + 2 * B := by ring
          wr_omega
        rw [hblk_eq, hpar_get, hbagB_eq, hbagP_eq]
        change let r' := refGraftEmitBlkAdhModel adh mapV (numV + m) adh.length r.1 r.2.2.1 r.2.2.2
          r'.1 ≤ nHx0 + 2 * (m + 1) * B ∧ nHx0 ≤ r'.1 ∧
          (r.2.1.set (nid blkV) (m + 1)).length = cap ∧ r'.2.1.length = hxU0.length ∧ r'.2.2.length = hxV0.length ∧
          (∀ s < cap, (∀ bIdx < m + 1, blkL.getD bIdx 0 ≠ s) → (r.2.1.set (nid blkV) (m + 1)).getD s 0 = 0) ∧
          (∀ bIdx < m + 1, (r.2.1.set (nid blkV) (m + 1)).getD (blkL.getD bIdx 0) 0 = bIdx + 1) ∧
          (∀ k < nHx0, r'.2.1.getD k 0 = hxU0.getD k 0 ∧ r'.2.2.getD k 0 = hxV0.getD k 0) ∧
          (∀ a b, (∃ k, nHx0 ≤ k ∧ k < r'.1 ∧ r'.2.1.getD k 0 = a ∧ r'.2.2.getD k 0 = b) ↔
            ∃ bIdx < m + 1, ∃ blkV' : V, blkL.getD bIdx 0 = nid blkV' ∧
              ∃ v ∈ AT.toRootedTD.adhesion blkV',
                0 < mapV.getD v 0 ∧
                ((a = numV + bIdx ∧ b = mapV.getD v 0 - 1) ∨
                 (a = mapV.getD v 0 - 1 ∧ b = numV + bIdx)))
        dsimp only
        have hemit_props := refGraftEmitBlkAdhModel_props adh mapV (numV + m) adh.length r.1 r.2.2.1 r.2.2.2
        have hemit_sp := refGraft_emitBlkAdh_spec (mapV := mapV) (blkNode := numV + m)
          hstep_capU hstep_capV adh.length le_rfl
        have hm_ne_prev : ∀ bIdx < m, blkL.getD bIdx 0 ≠ nid blkV := by
          intro bIdx hbIdx hEq
          have h1 := List.nodup_iff_injective_getElem.mp hblk_nd
          have heq_el : (blkL.take nBlk)[bIdx]'(by rw [List.length_take]; wr_omega) =
              (blkL.take nBlk)[m]'(by rw [List.length_take]; wr_omega) := by
            rw [List.getElem_take, List.getElem_take,
              ← List.getD_eq_getElem _ 0 (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega), hEq, hblk_eq]
          have hfin := h1 (a₁ := ⟨bIdx, by rw [List.length_take]; wr_omega⟩)
            (a₂ := ⟨m, by rw [List.length_take]; wr_omega⟩) heq_el
          have hval := congrArg Fin.val hfin; dsimp only at hval; wr_omega
        refine ⟨by have hep1 := hemit_props.1; have hmb : 2 * (m + 1) * B = 2 * m * B + 2 * B := (by ring); wr_omega,
          by have hep2 := hemit_props.2.1; wr_omega, by simp [hinL], hemit_props.2.2.1.trans hlu, hemit_props.2.2.2.trans hlv,
          ?_, ?_, ?_, ?_⟩
        · intro s hs hne
          have hne_m : nid blkV ≠ s := by rw [← hblk_eq]; exact hne m (by wr_omega)
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinL]; exact hs),
            List.getElem_set_ne hne_m, ← List.getD_eq_getElem _ _ (by rw [hinL]; exact hs)]
          exact hzero s hs fun j hj => hne j (by wr_omega)
        · intro bIdx hbIdx
          by_cases hbm : bIdx = m
          · subst bIdx; rw [hblk_eq]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinL]; exact hlt blkV), List.getElem_set_self]
          · have hb_lt : bIdx < m := by wr_omega
            have hne := hm_ne_prev bIdx hb_lt
            have hb_cap : blkL.getD bIdx 0 < cap := by
              obtain ⟨b', hb', _⟩ := hblk_inV bIdx (by wr_omega); rw [hb']; exact hlt b'
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinL]; exact hb_cap),
              List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hinL]; exact hb_cap)]
            exact hset bIdx hb_lt
        · intro k hk
          have h1 := hemit_sp.1 k (by wr_omega)
          exact ⟨h1.1.trans (hpres k hk).1, h1.2.trans (hpres k hk).2⟩
        · intro a b; constructor
          · rintro ⟨k, hk0, hk1, ha, hb⟩
            by_cases hkr : k < r.1
            · have h1 := hemit_sp.1 k hkr
              rw [h1.1] at ha; rw [h1.2] at hb
              obtain ⟨bIdx, hbIdx, b', hb', v, hv, hmv, hor⟩ := (hiff a b).mp ⟨k, hk0, hkr, ha, hb⟩
              exact ⟨bIdx, by wr_omega, b', hb', v, hv, hmv, hor⟩
            · obtain ⟨i, hi, hmv, hor⟩ := (hemit_sp.2 a b).mp ⟨k, by wr_omega, hk1, ha, hb⟩
              have hv_mem : adh.getD i 0 ∈ AT.toRootedTD.adhesion blkV :=
                (hadh_mem _).mp (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
              exact ⟨m, by wr_omega, blkV, hblk_eq, adh.getD i 0, hv_mem, hmv, hor⟩
          · rintro ⟨bIdx, hbIdx, b', hb', v, hv, hmv, hor⟩
            by_cases hbm : bIdx < m
            · obtain ⟨k, hk0, hk1, ha, hb⟩ := (hiff a b).mpr ⟨bIdx, hbm, b', hb', v, hv, hmv, hor⟩
              have h1 := hemit_sp.1 k hk1
              exact ⟨k, hk0, by wr_omega, h1.1.trans ha, h1.2.trans hb⟩
            · have hbeq : bIdx = m := by wr_omega
              subst bIdx
              have hb_eq : b' = blkV := hinj (hb'.symm.trans hblk_eq)
              subst b'
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hadh_mem v).mpr hv)
              obtain ⟨k, hk0, hk1, ha, hb⟩ := (hemit_sp.2 a b).mpr ⟨i, hi, by
                rwa [List.getD_eq_getElem _ _ hi], by rwa [List.getD_eq_getElem _ _ hi]⟩
              exact ⟨k, by wr_omega, hk1, ha, hb⟩
  exact hInv nBlk le_rfl

end RefGraftHxGraphBridge

/-! ## Section 5: Symmetric CSR BFS Connected Components (`refGraftBfsCompsModel`) -/

section RefGraftBfsCompsBridge

/-- Exact connected-component characterization of `refGraftBfsOneModel` on a symmetric CSR graph. -/
lemma refGraft_bfsOne_reach_closed {headL adjL : List ℕ} {N_H : ℕ}
    (hcsr : ∀ u < N_H, headL.getD u 0 ≤ headL.getD (u + 1) 0 ∧
      headL.getD (u + 1) 0 ≤ adjL.length ∧
      ∀ e, headL.getD u 0 ≤ e → e < headL.getD (u + 1) 0 → adjL.getD e 0 < N_H)
    (G : SimpleGraph (Fin N_H))
    (hG : ∀ (u v : Fin N_H), G.Adj u v ↔
      ∃ pos, headL.getD u.1 0 ≤ pos ∧ pos < headL.getD (u.1 + 1) 0 ∧ adjL.getD pos 0 = v.1)
    {cid s : ℕ} (hcid : cid < N_H) (hs : s < N_H)
    {comp0 q0 : List ℕ} (hcL : comp0.length = N_H) (hqL : N_H ≤ q0.length)
    (hsU : comp0.getD s N_H = N_H)
    (hcomp0_lt : ∀ u < N_H, comp0.getD u N_H = N_H ∨ comp0.getD u N_H < cid)
    (hclosed0 : ∀ (u v : Fin N_H), G.Adj u v → comp0.getD u.1 N_H < cid →
      comp0.getD v.1 N_H < cid) :
    let r := refGraftBfsOneModel headL adjL N_H s cid comp0 q0
    r.2.1.length = N_H ∧
    (∀ u < N_H, comp0.getD u N_H < cid → r.2.1.getD u N_H = comp0.getD u N_H) ∧
    (∀ (u : ℕ) (hu : u < N_H), comp0.getD u N_H = N_H →
      (r.2.1.getD u N_H = cid ↔ G.Reachable ⟨s, hs⟩ ⟨u, hu⟩) ∧
      (r.2.1.getD u N_H = N_H ↔ ¬ G.Reachable ⟨s, hs⟩ ⟨u, hu⟩)) := by
  have hRelaxInv : ∀ (u : Fin N_H) (k tail0 : ℕ) (c0 qCur : List ℕ),
      let lo := headL.getD u.1 0
      let hi := headL.getD (u.1 + 1) 0
      k ≤ hi - lo → c0.length = N_H → N_H ≤ qCur.length →
      tail0 + refGraftUnvisCard c0 N_H ≤ N_H →
      (∀ x < N_H, c0.getD x N_H = N_H ∨ c0.getD x N_H ≤ cid) →
      (∀ (x : ℕ) (hx : x < N_H), c0.getD x N_H = cid → G.Reachable ⟨s, hs⟩ ⟨x, hx⟩) →
      G.Reachable ⟨s, hs⟩ u →
      (∀ x < N_H, c0.getD x N_H = cid → ∃ idx < tail0, qCur.getD idx 0 = x) →
      (∀ idx < tail0, qCur.getD idx 0 < N_H ∧ c0.getD (qCur.getD idx 0) N_H = cid) →
      let res := refGraftRelaxAdjModel adjL lo N_H cid k tail0 c0 qCur
      (∀ x < N_H, res.2.1.getD x N_H = N_H ∨ res.2.1.getD x N_H ≤ cid) ∧
      (∀ (x : ℕ) (hx : x < N_H), res.2.1.getD x N_H = cid → G.Reachable ⟨s, hs⟩ ⟨x, hx⟩) ∧
      (∀ x < N_H, res.2.1.getD x N_H = cid → ∃ idx < res.1, res.2.2.getD idx 0 = x) ∧
      (∀ idx < res.1, res.2.2.getD idx 0 < N_H ∧ res.2.1.getD (res.2.2.getD idx 0) N_H = cid) ∧
      (∀ idx < tail0, res.2.2.getD idx 0 = qCur.getD idx 0) ∧
      (∀ pos, lo ≤ pos → pos < lo + k → res.2.1.getD (adjL.getD pos 0) N_H ≠ N_H) := by
    intro u k tail0 c0 qCur lo hi hk hc0L hq0L hcap0 hle0 hreach0 huR hinQ0 hqVal0
    induction k with
    | zero =>
      refine ⟨hle0, hreach0, hinQ0, hqVal0, fun _ _ => rfl, fun pos h1 h2 => by wr_omega⟩
    | succ k ih =>
      obtain ⟨hleC, hR, hinQ, hqVal, hqPres, hdone⟩ := ih (by wr_omega)
      rw [refGraftRelaxAdjModel_succ]
      wr_set res := refGraftRelaxAdjModel adjL lo N_H cid k tail0 c0 qCur
      have hpr := refGraftRelaxAdjModel_props headL adjL lo N_H cid k hcid
        (fun j hj => (hcsr u.1 u.2).2.2 (lo + j) (by wr_omega) (by wr_omega))
        tail0 c0 qCur hc0L (by wr_omega)
      have hres_tge : tail0 ≤ res.1 := hpr.1
      have hres_cL : res.2.1.length = N_H := hpr.2.1
      have hres_qL : res.2.2.length = qCur.length := hpr.2.2.1
      have hres_inv : res.1 + refGraftUnvisCard res.2.1 N_H = tail0 + refGraftUnvisCard c0 N_H := hpr.2.2.2.1
      wr_set w := adjL.getD (lo + k) 0
      have hw_lt : w < N_H := (hcsr u.1 u.2).2.2 (lo + k) (by wr_omega) (by wr_omega)
      have huw : G.Adj u ⟨w, hw_lt⟩ := (hG u ⟨w, hw_lt⟩).mpr ⟨lo + k, by wr_omega, by wr_omega, rfl⟩
      have hwR : G.Reachable ⟨s, hs⟩ ⟨w, hw_lt⟩ := huR.trans huw.reachable
      by_cases hwU : res.2.1.getD w N_H = N_H
      · rw [ite_eq_left_iff.mpr fun h => absurd hwU h]; dsimp only
        have hpos_card : 1 ≤ refGraftUnvisCard res.2.1 N_H :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, hwU⟩⟩
        have ht_lt : res.1 < res.2.2.length := by wr_omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxw : x = w
          · subst x; right
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hx), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hx),
              List.getElem_set_ne (Ne.symm hxw), ← List.getD_eq_getElem _ _ (by rw [hres_cL]; exact hx)]
            exact hleC x hx
        · intro x hx hxc
          by_cases hxw : x = w
          · subst x; exact hwR
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hx),
              List.getElem_set_ne (Ne.symm hxw), ← List.getD_eq_getElem _ _ (by rw [hres_cL]; exact hx)] at hxc
            exact hR x hx hxc
        · intro x hx hxc
          by_cases hxw : x = w
          · subst x
            exact ⟨res.1, by wr_omega, by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact ht_lt), List.getElem_set_self]⟩
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hx),
              List.getElem_set_ne (Ne.symm hxw), ← List.getD_eq_getElem _ _ (by rw [hres_cL]; exact hx)] at hxc
            obtain ⟨idx, hidx, hqidx⟩ := hinQ x hx hxc
            refine ⟨idx, by wr_omega, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega), hqidx]
        · intro idx hidx
          by_cases hidx_eq : idx = res.1
          · subst idx
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact ht_lt), List.getElem_set_self]
            exact ⟨hw_lt, by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hw_lt), List.getElem_set_self]⟩
          · have hidx_lt : idx < res.1 := by wr_omega
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
            obtain ⟨h1, h2⟩ := hqVal idx hidx_lt
            have hne_w : res.2.2.getD idx 0 ≠ w := fun h => by rw [h, hwU] at h2; wr_omega
            refine ⟨h1, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact h1),
              List.getElem_set_ne (Ne.symm hne_w), ← List.getD_eq_getElem _ _ (by rw [hres_cL]; exact h1), h2]
        · intro idx hidx
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega),
            List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
          exact hqPres idx hidx
        · intro pos hp1 hp2
          by_cases hpeq : pos = lo + k
          · subst pos
            change (res.2.1.set w cid).getD w N_H ≠ N_H
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hw_lt), List.getElem_set_self]
            wr_omega
          · have hne := hdone pos hp1 (by wr_omega)
            wr_set w' := adjL.getD pos 0
            have hw'_lt : w' < N_H := (hcsr u.1 u.2).2.2 pos hp1 (by wr_omega)
            by_cases hww : w' = w
            · rw [hww, List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hw_lt), List.getElem_set_self]
              wr_omega
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hres_cL]; exact hw'_lt),
                List.getElem_set_ne (Ne.symm hww), ← List.getD_eq_getElem _ _ (by rw [hres_cL]; exact hw'_lt)]
              exact hne
      · rw [ite_eq_right_iff.mpr fun h => absurd h hwU]
        refine ⟨hleC, hR, hinQ, hqVal, hqPres, fun pos hp1 hp2 => ?_⟩
        by_cases hpeq : pos = lo + k
        · subst pos; exact hwU
        · exact hdone pos hp1 (by wr_omega)
  have hLoopInv : ∀ fuel head tail (cCur qCur : List ℕ) (hht : head ≤ tail),
      cCur.length = N_H → N_H ≤ qCur.length →
      tail + refGraftUnvisCard cCur N_H ≤ N_H →
      (∀ x < N_H, cCur.getD x N_H = N_H ∨ cCur.getD x N_H ≤ cid) →
      (∀ (x : ℕ) (hx : x < N_H), cCur.getD x N_H = cid → G.Reachable ⟨s, hs⟩ ⟨x, hx⟩) →
      (∀ x < N_H, cCur.getD x N_H = cid → ∃ idx < tail, qCur.getD idx 0 = x) →
      ∀ (hqVal : ∀ idx < tail, qCur.getD idx 0 < N_H ∧ cCur.getD (qCur.getD idx 0) N_H = cid),
      (∀ idx (hi : idx < head), ∀ (v : Fin N_H),
        G.Adj ⟨qCur.getD idx 0, (hqVal idx (lt_of_lt_of_le hi hht)).1⟩ v →
        cCur.getD v.1 N_H ≠ N_H) →
      let res := refGraftBfsOneLoop headL adjL N_H cid fuel head tail cCur qCur
      (∀ (x : ℕ) (hx : x < N_H), res.2.1.getD x N_H = cid → G.Reachable ⟨s, hs⟩ ⟨x, hx⟩) ∧
      (tail + refGraftUnvisCard cCur N_H - head ≤ fuel →
        ∀ (x : ℕ) (hx : x < N_H), res.2.1.getD x N_H = cid →
          ∀ (v : Fin N_H), G.Adj ⟨x, hx⟩ v → res.2.1.getD v.1 N_H ≠ N_H) := by
    intro fuel; induction fuel with
    | zero =>
      intro head tail cCur qCur hht hcL' hqL' hcap' _ hR hinQ hqVal hAdjDone
      dsimp only [refGraftBfsOneLoop]
      refine ⟨hR, fun hfuel x hx hxc v hadj => ?_⟩
      have hht_eq : head = tail := by wr_omega
      obtain ⟨idx, hidx, hqeq⟩ := hinQ x hx hxc
      have h1 := hAdjDone idx (by wr_omega) v
      have hsub : (⟨qCur.getD idx 0, (hqVal idx hidx).1⟩ : Fin N_H) = ⟨x, hx⟩ := Fin.ext hqeq
      rw [hsub] at h1; exact h1 hadj
    | succ fuel ih =>
      intro head tail cCur qCur hht hcL' hqL' hcap' hleC hR hinQ hqVal hAdjDone
      dsimp only [refGraftBfsOneLoop]
      by_cases hlt : head < tail
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
        wr_set u := qCur.getD head 0
        have hu_lt : u < N_H := (hqVal head hlt).1
        have hu_cid : cCur.getD u N_H = cid := (hqVal head hlt).2
        have huR : G.Reachable ⟨s, hs⟩ ⟨u, hu_lt⟩ := hR u hu_lt hu_cid
        wr_set lo := headL.getD u 0
        wr_set hi := headL.getD (u + 1) 0
        have hlo_hi : lo ≤ hi := (hcsr u hu_lt).1
        wr_set rel := refGraftRelaxAdjModel adjL lo N_H cid (hi - lo) tail cCur qCur
        have hrel_pr := refGraftRelaxAdjModel_props headL adjL lo N_H cid (hi - lo) hcid
          (fun j hj => (hcsr u hu_lt).2.2 (lo + j) (by wr_omega) (by wr_omega))
          tail cCur qCur hcL' (by wr_omega)
        have hrel_tge : tail ≤ rel.1 := hrel_pr.1
        have hrel_cL : rel.2.1.length = N_H := hrel_pr.2.1
        have hrel_qL : rel.2.2.length = qCur.length := hrel_pr.2.2.1
        have hrel_card : rel.1 + refGraftUnvisCard rel.2.1 N_H = tail + refGraftUnvisCard cCur N_H := hrel_pr.2.2.2.1
        have hrel_inv := hRelaxInv ⟨u, hu_lt⟩ (hi - lo) tail cCur qCur le_rfl hcL' hqL' hcap'
          hleC hR huR hinQ hqVal
        dsimp only at hrel_inv
        have hrel_eq : refGraftRelaxAdjModel adjL (headL.getD u 0) N_H cid (hi - lo) tail cCur qCur = rel := rfl
        rw [hrel_eq] at hrel_inv
        have hAdjDone' : ∀ idx (hi' : idx < head + 1), ∀ (v : Fin N_H),
            G.Adj ⟨rel.2.2.getD idx 0, (hrel_inv.2.2.2.1 idx (by wr_omega)).1⟩ v →
            rel.2.1.getD v.1 N_H ≠ N_H := by
          intro idx hidx v hadj
          by_cases hidx_h : idx < head
          · have hqeq := hrel_inv.2.2.2.2.1 idx (by wr_omega)
            have hsub : (⟨rel.2.2.getD idx 0, (hrel_inv.2.2.2.1 idx (by wr_omega)).1⟩ : Fin N_H) =
                ⟨qCur.getD idx 0, (hqVal idx (by wr_omega)).1⟩ := Fin.ext hqeq
            rw [hsub] at hadj
            have hne0 := hAdjDone idx hidx_h v hadj
            rw [hrel_pr.2.2.2.2.2.1 v.1 v.2 hne0]; exact hne0
          · have hidxeq : idx = head := by wr_omega
            subst idx
            have hqeq : rel.2.2.getD head 0 = u := hrel_inv.2.2.2.2.1 head hlt
            have hsub : (⟨rel.2.2.getD head 0, (hrel_inv.2.2.2.1 head (by wr_omega)).1⟩ : Fin N_H) = ⟨u, hu_lt⟩ := Fin.ext hqeq
            rw [hsub] at hadj
            obtain ⟨pos, hp1, hp2, hpos_eq⟩ := (hG ⟨u, hu_lt⟩ v).mp hadj
            dsimp only at hp1 hp2
            have hdone_pos := hrel_inv.2.2.2.2.2 pos hp1 (by dsimp only [lo, hi]; wr_omega)
            rwa [hpos_eq] at hdone_pos
        have hih := ih (head + 1) rel.1 rel.2.1 rel.2.2 (by wr_omega) hrel_cL (by wr_omega) (by wr_omega)
          hrel_inv.1 hrel_inv.2.1 hrel_inv.2.2.1 hrel_inv.2.2.2.1 hAdjDone'
        exact ⟨hih.1, fun hfuel => hih.2 (by wr_omega)⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        have hht_eq : head = tail := by wr_omega
        refine ⟨hR, fun _ x hx hxc v hadj => ?_⟩
        obtain ⟨idx, hidx, hqeq⟩ := hinQ x hx hxc
        have h1 := hAdjDone idx (by wr_omega) v
        have hsub : (⟨qCur.getD idx 0, (hqVal idx hidx).1⟩ : Fin N_H) = ⟨x, hx⟩ := Fin.ext hqeq
        rw [hsub] at h1; exact h1 hadj
  -- Apply `refGraftBfsOneLoop_props` and `hLoopInv` to initial state `(0, 1, comp0.set s cid, q0.set 0 s)`:
  dsimp only [refGraftBfsOneModel]
  have hcard_pos : 1 ≤ refGraftUnvisCard comp0 N_H :=
    Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsU⟩⟩
  have hcard_s := refGraftUnvisCard_set_visited comp0 N_H s cid hcL hs hsU hcid
  have hcard_le : refGraftUnvisCard comp0 N_H ≤ N_H := by
    calc refGraftUnvisCard comp0 N_H ≤ (Finset.range N_H).card := Finset.card_filter_le ..
      _ = N_H := Finset.card_range N_H
  have hcs_get : (comp0.set s cid).getD s N_H = cid := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hs), List.getElem_set_self]
  have hqs_get : (q0.set 0 s).getD 0 0 = s := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; wr_omega), List.getElem_set_self]
  have hlp := refGraftBfsOneLoop_props headL adjL N_H cid hcid
    (fun x hx => (hcsr x hx).2.2) N_H 0 1 (comp0.set s cid) (q0.set 0 s)
    (by wr_omega) (by rw [List.length_set, hcL]) (by rw [List.length_set]; wr_omega) (by wr_omega)
    (fun i h1 h2 => by have hi0 : i = 0 := (by wr_omega); subst hi0; rw [hqs_get]; exact ⟨hs, hcs_get⟩)
  have hli := hLoopInv N_H 0 1 (comp0.set s cid) (q0.set 0 s)
    (by wr_omega) (by rw [List.length_set, hcL]) (by rw [List.length_set]; exact hqL) (by wr_omega)
    (fun x hx => by
      by_cases hxs : x = s
      · subst x; right; rw [hcs_get]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hx),
          List.getElem_set_ne (Ne.symm hxs), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact hx)]
        rcases hcomp0_lt x hx with h | h; exact Or.inl h; exact Or.inr (by wr_omega))
    (fun x hx hxc => by
      by_cases hxs : x = s
      · subst x; exact SimpleGraph.Reachable.refl _
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hx),
          List.getElem_set_ne (Ne.symm hxs), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact hx)] at hxc
        rcases hcomp0_lt x hx with h | h
        · rw [h] at hxc; wr_omega
        · wr_omega)
    (fun x hx hxc => by
      by_cases hxs : x = s
      · subst x; exact ⟨0, by wr_omega, hqs_get⟩
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hx),
          List.getElem_set_ne (Ne.symm hxs), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact hx)] at hxc
        rcases hcomp0_lt x hx with h | h
        · rw [h] at hxc; wr_omega
        · wr_omega)
    (fun idx hidx => by have h0 : idx = 0 := (by wr_omega); subst h0; rw [hqs_get]; exact ⟨hs, hcs_get⟩)
    (fun _ hi => by wr_omega)
  have hpres_old : ∀ u < N_H, comp0.getD u N_H < cid →
      (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD u N_H =
        comp0.getD u N_H := by
    intro u hu hlt
    have hus : u ≠ s := fun h => by rw [h, hsU] at hlt; wr_omega
    have h1 : (comp0.set s cid).getD u N_H = comp0.getD u N_H := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hu),
        List.getElem_set_ne (Ne.symm hus), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact hu)]
    rw [hlp.2.2.2.2.2.1 u hu (by rw [h1]; wr_omega), h1]
  have hstep_cid : ∀ (x y : Fin N_H),
      (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD x.1 N_H = cid →
      G.Adj x y →
      (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD y.1 N_H = cid := by
    intro x y hxc hxy
    have hy_ne := hli.2 (by wr_omega) x.1 x.2 hxc y hxy
    by_cases hy0 : comp0.getD y.1 N_H = N_H
    · by_cases hys : y.1 = s
      · rw [hys, hlp.2.2.2.2.2.1 s hs (by rw [hcs_get]; wr_omega), hcs_get]
      · have h1 : (comp0.set s cid).getD y.1 N_H = N_H := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact y.2),
            List.getElem_set_ne (Ne.symm hys), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact y.2), hy0]
        rcases hlp.2.2.2.2.2.2.1 y.1 y.2 h1 with hU | hC
        · exact absurd hU hy_ne
        · exact hC
    · exfalso
      have hylt : comp0.getD y.1 N_H < cid := by
        rcases hcomp0_lt y.1 y.2 with h | h; exact absurd h hy0; exact h
      have hxR : G.Reachable ⟨s, hs⟩ x := hli.1 x.1 x.2 hxc
      have hyR : G.Reachable y ⟨s, hs⟩ := (hxR.trans hxy.reachable).symm
      obtain ⟨w⟩ := hyR
      have hprop : ∀ {a b : Fin N_H}, G.Walk a b → comp0.getD a.1 N_H < cid → comp0.getD b.1 N_H < cid := by
        intro a b w'
        induction w' with
        | nil => intro h; exact h
        | cons hab _ ih => intro ha; exact ih (hclosed0 _ _ hab ha)
      have hs_lt := hprop w hylt; rw [hsU] at hs_lt; wr_omega
  have hreach_cid : ∀ (u : Fin N_H), G.Reachable ⟨s, hs⟩ u →
      (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD u.1 N_H = cid := by
    intro u hru
    obtain ⟨w⟩ := hru
    have hprop : ∀ {a b : Fin N_H}, G.Walk a b →
        (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD a.1 N_H = cid →
        (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD b.1 N_H = cid := by
      intro a b w'
      induction w' with
      | nil => intro h; exact h
      | cons hab _ ih => intro ha; exact ih (hstep_cid _ _ ha hab)
    exact hprop w (by rw [hlp.2.2.2.2.2.1 s hs (by rw [hcs_get]; wr_omega), hcs_get])
  refine ⟨hlp.1, hpres_old, fun u hu hu0 => ?_⟩
  have hiff_cid : (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD u N_H = cid ↔
      G.Reachable ⟨s, hs⟩ ⟨u, hu⟩ :=
    ⟨hli.1 u hu, hreach_cid ⟨u, hu⟩⟩
  refine ⟨hiff_cid, ?_⟩
  by_cases hus : u = s
  · subst u
    have h1 : (refGraftBfsOneLoop headL adjL N_H cid N_H 0 1 (comp0.set s cid) (q0.set 0 s)).2.1.getD s N_H = cid :=
      hreach_cid ⟨s, hs⟩ (SimpleGraph.Reachable.refl _)
    rw [h1]; exact ⟨fun h => by wr_omega, fun h => absurd (SimpleGraph.Reachable.refl _) h⟩
  · have h1 : (comp0.set s cid).getD u N_H = N_H := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hcL]; exact hu),
        List.getElem_set_ne (Ne.symm hus), ← List.getD_eq_getElem _ _ (by rw [hcL]; exact hu), hu0]
    rcases hlp.2.2.2.2.2.2.1 u hu h1 with hU | hC
    · rw [hU]; exact ⟨fun _ hr => by have := hiff_cid.mpr hr; wr_omega, fun _ => rfl⟩
    · rw [hC]; exact ⟨fun h => by wr_omega, fun h => absurd (hiff_cid.mp hC) h⟩

/-- Pass 2 (`refGraftBfsBlkLoop`) connected-component invariant, factored out cleanly
from Pass 1 so the local context stays small and fast. -/
private lemma refGraft_bfsBlk_spec {numV nBlk : ℕ}
    (G : SimpleGraph (Fin (numV + nBlk)))
    (cid1 : ℕ) (comp1 isUnb1 blkOf1 : List ℕ)
    (hcard1 : cid1 + refGraftUnvisCard comp1 (numV + nBlk) ≤ numV + nBlk)
    (hcL1 : comp1.length = numV + nBlk) (huL1 : isUnb1.length = numV + nBlk)
    (hbL1 : blkOf1.length = numV + nBlk)
    (hvisV1 : ∀ u < numV, comp1.getD u (numV + nBlk) < cid1)
    (hall1 : ∀ u < numV + nBlk, comp1.getD u (numV + nBlk) = numV + nBlk ∨ comp1.getD u (numV + nBlk) < cid1)
    (heq1 : ∀ u v : Fin (numV + nBlk), comp1.getD u.1 (numV + nBlk) < cid1 →
      (comp1.getD u.1 (numV + nBlk) = comp1.getD v.1 (numV + nBlk) ↔ G.Reachable u v))
    (hcid1' : ∀ cid < cid1, isUnb1.getD cid 0 = 1 ∧ ∃ s < numV, comp1.getD s (numV + nBlk) = cid)
    (hisol' : ∀ (bIdx : ℕ) (hbIdx : bIdx < nBlk), comp1.getD (numV + bIdx) (numV + nBlk) = numV + nBlk →
      ∀ (v : Fin (numV + nBlk)), ¬ G.Adj ⟨numV + bIdx, by wr_omega⟩ v) :
    ∀ k ≤ nBlk,
      let r2 := refGraftBfsBlkLoop numV (numV + nBlk) k cid1 comp1 isUnb1 blkOf1
      (∀ u < numV + nBlk, r2.2.1.getD u (numV + nBlk) = numV + nBlk ∨ r2.2.1.getD u (numV + nBlk) < r2.1) ∧
      (∀ u < numV + k, r2.2.1.getD u (numV + nBlk) < r2.1) ∧
      (∀ u < numV + nBlk, comp1.getD u (numV + nBlk) < cid1 → r2.2.1.getD u (numV + nBlk) = comp1.getD u (numV + nBlk)) ∧
      (∀ u v : Fin (numV + nBlk), r2.2.1.getD u.1 (numV + nBlk) < r2.1 →
        (r2.2.1.getD u.1 (numV + nBlk) = r2.2.1.getD v.1 (numV + nBlk) ↔ G.Reachable u v)) ∧
      (∀ cid < r2.1,
        (r2.2.2.1.getD cid 0 = 1 ∧ ∃ s < numV, r2.2.1.getD s (numV + nBlk) = cid) ∨
        (r2.2.2.1.getD cid 0 = 0 ∧
          let bIdx := r2.2.2.2.getD cid 0
          bIdx < k ∧ r2.2.1.getD (numV + bIdx) (numV + nBlk) = cid ∧
          ∀ u : Fin (numV + nBlk), r2.2.1.getD u.1 (numV + nBlk) = cid ↔ u.1 = numV + bIdx)) := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [refGraftBfsBlkLoop]
    refine ⟨hall1, fun u hu => hvisV1 u (by wr_omega), fun _ _ _ => rfl, heq1,
      fun cid hcid' => Or.inl (hcid1' cid hcid')⟩
  | succ k ih =>
    intro hk
    obtain ⟨hall, hvis_k, hpres1, heqR, hcid_all⟩ := ih (by wr_omega)
    dsimp only [refGraftBfsBlkLoop]
    wr_set r2 := refGraftBfsBlkLoop numV (numV + nBlk) k cid1 comp1 isUnb1 blkOf1
    have hpr2 := refGraftBfsBlkLoop_props numV nBlk cid1 comp1 isUnb1 blkOf1 hcL1 hcard1 k (by wr_omega)
    have hr2_card : r2.1 + refGraftUnvisCard r2.2.1 (numV + nBlk) ≤ numV + nBlk := hpr2.1
    have hr2_cL : r2.2.1.length = numV + nBlk := hpr2.2.1
    have hr2_uL : r2.2.2.1.length = numV + nBlk := hpr2.2.2.1.trans huL1
    have hr2_bL : r2.2.2.2.length = numV + nBlk := hpr2.2.2.2.trans hbL1
    clear hpr2
    by_cases hkU : r2.2.1.getD (numV + k) (numV + nBlk) = numV + nBlk
    · rw [ite_eq_left_iff.mpr fun h => absurd hkU h]; dsimp only
      have hpos_card : 1 ≤ refGraftUnvisCard r2.2.1 (numV + nBlk) :=
        Finset.card_pos.mpr ⟨numV + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hkU⟩⟩
      have hcid_lt : r2.1 < numV + nBlk := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos_card) hr2_card
      have hcid1_le : cid1 ≤ numV + nBlk := le_trans (Nat.le_add_right _ _) hcard1
      have hkU1 : comp1.getD (numV + k) (numV + nBlk) = numV + nBlk := by
        rcases hall1 (numV + k) (by wr_omega) with h | h
        · exact h
        · have hEq := hpres1 (numV + k) (by wr_omega) h
          rw [hkU] at hEq
          exact absurd (hEq ▸ h) (Nat.not_lt.mpr hcid1_le)
      have hisol_k := hisol' k (by wr_omega) hkU1
      have hreach_k : ∀ (v : Fin (numV + nBlk)), G.Reachable ⟨numV + k, by wr_omega⟩ v ↔ v.1 = numV + k := by
        intro v; constructor
        · rintro ⟨w⟩
          cases w with
          | nil => rfl
          | cons hadj _ => exact absurd hadj (hisol_k _)
        · intro hv
          have hEq : (⟨numV + k, by wr_omega⟩ : Fin (numV + nBlk)) = v := Fin.ext hv.symm
          rw [hEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        by_cases huk : u = numV + k
        · subst u; right
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact hu), List.getElem_set_self]
          exact Nat.lt_succ_self _
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact hu),
            List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact hu)]
          rcases hall u hu with h | h; exact Or.inl h; exact Or.inr (Nat.lt_succ_of_lt h)
      · intro u hu
        by_cases huk : u = numV + k
        · subst u
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
          exact Nat.lt_succ_self _
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega),
            List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; wr_omega)]
          exact Nat.lt_succ_of_lt (hvis_k u (by wr_omega))
      · intro u hu hu1
        have huk : u ≠ numV + k := fun h => by
          rw [h, hkU1] at hu1
          exact Nat.not_lt.mpr hcid1_le hu1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact hu),
          List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact hu)]
        exact hpres1 u hu hu1
      · intro u v hu
        by_cases huk : u.1 = numV + k
        · have hu_fin : u = ⟨numV + k, by wr_omega⟩ := Fin.ext huk
          rw [hu_fin, hreach_k v]
          dsimp only
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
          by_cases hvk : v.1 = numV + k
          · rw [hvk, List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
            simp
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact v.2),
              List.getElem_set_ne (Ne.symm hvk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact v.2)]
            rcases hall v.1 v.2 with h | h
            · rw [h]; exact ⟨fun heq => absurd heq.symm (Nat.ne_of_gt hcid_lt), fun heq => absurd heq hvk⟩
            · exact ⟨fun heq => absurd heq.symm (Nat.ne_of_lt h), fun heq => absurd heq hvk⟩
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact u.2),
            List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact u.2)] at hu ⊢
          have hu_lt : r2.2.1.getD u.1 (numV + nBlk) < r2.1 := by
            rcases hall u.1 u.2 with h | h
            · rw [h] at hu; exact absurd hu (Nat.not_lt.mpr hcid_lt)
            · exact h
          by_cases hvk : v.1 = numV + k
          · have hv_fin : v = ⟨numV + k, by wr_omega⟩ := Fin.ext hvk
            rw [hv_fin]
            dsimp only
            have hv_get : (r2.2.1.set (numV + k) r2.1).getD (numV + k) (numV + nBlk) = r2.1 := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
            rw [hv_get]
            constructor
            · intro h; exact absurd h (Nat.ne_of_lt hu_lt)
            · intro huv; exact absurd ((hreach_k u).mp huv.symm) huk
          · have hv_get : (r2.2.1.set (numV + k) r2.1).getD v.1 (numV + nBlk) = r2.2.1.getD v.1 (numV + nBlk) := by
              rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact v.2),
                List.getElem_set_ne (Ne.symm hvk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact v.2)]
            rw [hv_get]
            exact heqR u v hu_lt
      · intro cid hcid'
        by_cases hcr : cid = r2.1
        · subst cid; right
          refine ⟨by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_uL]; exact hcid_lt),
            List.getElem_set_self], ?_⟩
          have hb_get : (r2.2.2.2.set r2.1 k).getD r2.1 0 = k := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_bL]; exact hcid_lt),
              List.getElem_set_self]
          rw [hb_get]
          refine ⟨by wr_omega,
            by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self],
            fun u => ?_⟩
          by_cases huk : u.1 = numV + k
          · rw [huk, List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
            simp
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact u.2),
              List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact u.2)]
            rcases hall u.1 u.2 with h | h
            · rw [h]; exact ⟨fun heq => absurd heq (Nat.ne_of_gt hcid_lt), fun heq => absurd heq huk⟩
            · exact ⟨fun heq => absurd heq (Nat.ne_of_lt h), fun heq => absurd heq huk⟩
        · have hlt_r : cid < r2.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hcid') hcr
          have hcid_n : cid < numV + nBlk := lt_trans hlt_r hcid_lt
          have hisU_get : (r2.2.2.1.set r2.1 0).getD cid 0 = r2.2.2.1.getD cid 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_uL]; exact hcid_n),
              List.getElem_set_ne (Ne.symm hcr),
              ← List.getD_eq_getElem _ _ (by rw [hr2_uL]; exact hcid_n)]
          have hblk_get : (r2.2.2.2.set r2.1 k).getD cid 0 = r2.2.2.2.getD cid 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_bL]; exact hcid_n),
              List.getElem_set_ne (Ne.symm hcr),
              ← List.getD_eq_getElem _ _ (by rw [hr2_bL]; exact hcid_n)]
          rcases hcid_all cid hlt_r with ⟨h1, s, hs, hsc⟩ | ⟨h0, hb_lt, hbc, hallu⟩
          · left
            refine ⟨by rw [hisU_get, h1], s, hs, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega),
              List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; wr_omega), hsc]
          · right; rw [hisU_get, hblk_get]
            refine ⟨h0, Nat.lt_succ_of_lt hb_lt, ?_, fun u => ?_⟩
            · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega),
                List.getElem_set_ne (by wr_omega), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; wr_omega), hbc]
            · by_cases huk : u.1 = numV + k
              · rw [huk, List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; wr_omega), List.getElem_set_self]
                constructor
                · intro h; exact absurd h.symm (Nat.ne_of_lt hlt_r)
                · intro h; wr_omega
              · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr2_cL]; exact u.2),
                  List.getElem_set_ne (Ne.symm huk), ← List.getD_eq_getElem _ _ (by rw [hr2_cL]; exact u.2)]
                exact hallu u
    · rw [ite_eq_right_iff.mpr fun h => absurd h hkU]
      have hkV : r2.2.1.getD (numV + k) (numV + nBlk) < r2.1 := by
        rcases hall (numV + k) (by wr_omega) with h | h; exact absurd h hkU; exact h
      refine ⟨hall, fun u hu => by
          by_cases huk : u = numV + k
          · subst u; exact hkV
          · exact hvis_k u (by wr_omega),
        hpres1, heqR, fun cid hcid' => ?_⟩
      rcases hcid_all cid hcid' with h | ⟨h0, hb_lt, hbc, hallu⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, Nat.lt_succ_of_lt hb_lt, hbc, hallu⟩

/-- Exact connected-component theorem for `refGraftBfsCompsModel` on a symmetric CSR graph where
no edges exist between blockages (`u ≥ numV, v ≥ numV → ¬ G.Adj u v`):
1. `compId[u] = compId[v] ↔ G.Reachable u v` for all `u, v : Fin (numV + nBlk)`.
2. Every `cid < numComps` is non-empty (`∃ u, compId[u] = cid`).
3. `isUnb[cid] = 1` iff the component of `cid` contains a vertex `< numV`.
4. `isUnb[cid] = 0` iff the component of `cid` is a singleton `{numV + blkOfCid[cid]}` (isolated blockage). -/
theorem refGraft_bfsComps_spec {headL adjL isUnb0 blkOf0 q0 : List ℕ} {numV nBlk : ℕ}
    (hcsr : ∀ u < numV + nBlk, headL.getD u 0 ≤ headL.getD (u + 1) 0 ∧
      headL.getD (u + 1) 0 ≤ adjL.length ∧
      ∀ e, headL.getD u 0 ≤ e → e < headL.getD (u + 1) 0 → adjL.getD e 0 < numV + nBlk)
    (G : SimpleGraph (Fin (numV + nBlk)))
    (hG : ∀ (u v : Fin (numV + nBlk)), G.Adj u v ↔
      ∃ pos, headL.getD u.1 0 ≤ pos ∧ pos < headL.getD (u.1 + 1) 0 ∧ adjL.getD pos 0 = v.1)
    (hnoBlkBlk : ∀ (u v : Fin (numV + nBlk)), numV ≤ u.1 → numV ≤ v.1 → ¬ G.Adj u v)
    (hisU0 : isUnb0.length = numV + nBlk) (hblk0 : blkOf0.length = numV + nBlk)
    (hqL : numV + nBlk ≤ q0.length) :
    let N_H := numV + nBlk
    let r := refGraftBfsCompsModel numV nBlk headL adjL isUnb0 blkOf0 q0
    r.1 ≤ N_H ∧ r.2.1.length = N_H ∧ r.2.2.1.length = N_H ∧ r.2.2.2.1.length = N_H ∧
    (∀ u < N_H, r.2.1.getD u N_H < r.1) ∧
    (∀ u v : Fin N_H, r.2.1.getD u.1 N_H = r.2.1.getD v.1 N_H ↔ G.Reachable u v) ∧
    (∀ cid < r.1,
      (r.2.2.1.getD cid 0 = 1 ∧ ∃ s < numV, r.2.1.getD s N_H = cid) ∨
      (r.2.2.1.getD cid 0 = 0 ∧
        let bIdx := r.2.2.2.1.getD cid 0
        bIdx < nBlk ∧ r.2.1.getD (numV + bIdx) N_H = cid ∧
        ∀ u : Fin N_H, r.2.1.getD u.1 N_H = cid ↔ u.1 = numV + bIdx)) := by
  -- Pass 1 invariant (`refGraftBfsUnbLoop`):
  have hUnb : ∀ (k : ℕ) (hk_le : k ≤ numV),
      let r := refGraftBfsUnbLoop headL adjL (numV + nBlk) nBlk k 0 (List.replicate (numV + nBlk) (numV + nBlk)) isUnb0 blkOf0 q0
      (∀ (u : ℕ) (hu : u < numV + nBlk), r.2.1.getD u (numV + nBlk) < r.1 ↔
        ∃ (s : ℕ) (hs : s < k), G.Reachable ⟨s, by wr_omega⟩ ⟨u, hu⟩) ∧
      (∀ u v : Fin (numV + nBlk), r.2.1.getD u.1 (numV + nBlk) < r.1 →
        (r.2.1.getD u.1 (numV + nBlk) = r.2.1.getD v.1 (numV + nBlk) ↔ G.Reachable u v)) ∧
      (∀ cid < r.1, r.2.2.1.getD cid 0 = 1 ∧ ∃ s < k, r.2.1.getD s (numV + nBlk) = cid) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun u hu => by
        dsimp only [refGraftBfsUnbLoop]
        rw [List.getD_eq_getElem _ _ (by simp; exact hu), List.getElem_replicate]
        simp,
        fun u _ h => by dsimp only [refGraftBfsUnbLoop] at h; wr_omega,
        fun _ h => by dsimp only [refGraftBfsUnbLoop] at h; wr_omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨hvis, heqR, hcid_unb⟩ := ih (by wr_omega)
      dsimp only [refGraftBfsUnbLoop]
      wr_set r := refGraftBfsUnbLoop headL adjL (numV + nBlk) nBlk k 0 (List.replicate (numV + nBlk) (numV + nBlk)) isUnb0 blkOf0 q0
      have hpr := refGraftBfsUnbLoop_props headL adjL numV nBlk hcsr isUnb0 blkOf0 q0 hqL k (by wr_omega)
      have hr_card : r.1 + refGraftUnvisCard r.2.1 (numV + nBlk) ≤ numV + nBlk := hpr.1
      have hr_cL : r.2.1.length = numV + nBlk := hpr.2.1
      have hr_uL : r.2.2.1.length = isUnb0.length := hpr.2.2.1
      have hr_qL : r.2.2.2.2.length = q0.length := hpr.2.2.2.2.1
      have hr_all : ∀ u < numV + nBlk, r.2.1.getD u (numV + nBlk) = numV + nBlk ∨ r.2.1.getD u (numV + nBlk) < r.1 :=
        hpr.2.2.2.2.2.2.2
      have hclosed : ∀ (u v : Fin (numV + nBlk)), G.Adj u v → r.2.1.getD u.1 (numV + nBlk) < r.1 →
          r.2.1.getD v.1 (numV + nBlk) < r.1 := fun u v huv hu => by
        obtain ⟨s, hs, hsu⟩ := (hvis u.1 u.2).mp hu
        exact (hvis v.1 v.2).mpr ⟨s, hs, hsu.trans huv.reachable⟩
      by_cases hkU : r.2.1.getD k (numV + nBlk) = numV + nBlk
      · rw [ite_eq_left_iff.mpr fun h => absurd hkU h]; dsimp only
        have hpos_card : 1 ≤ refGraftUnvisCard r.2.1 (numV + nBlk) :=
          Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by wr_omega), hkU⟩⟩
        have hcid_lt : r.1 < numV + nBlk := by wr_omega
        have hone := refGraft_bfsOne_reach_closed hcsr G hG hcid_lt (by wr_omega)
          hr_cL (by rw [hr_qL]; exact hqL) hkU hr_all hclosed
        wr_set r1 := refGraftBfsOneModel headL adjL (numV + nBlk) k r.1 r.2.1 r.2.2.2.2
        refine ⟨?_, ?_, ?_⟩
        · intro u hu
          rcases hr_all u hu with huU | huV
          · have h1 := hone.2.2 u hu huU
            constructor
            · intro hlt
              have hEq : r1.2.1.getD u (numV + nBlk) = r.1 := by
                by_contra hne
                have hnotR : ¬ G.Reachable ⟨k, by wr_omega⟩ ⟨u, hu⟩ := fun hr => hne (h1.1.mpr hr)
                have := h1.2.mpr hnotR; wr_omega
              exact ⟨k, by wr_omega, h1.1.mp hEq⟩
            · rintro ⟨s, hs, hsu⟩
              by_cases hsk : s < k
              · have := (hvis u hu).mpr ⟨s, hsk, hsu⟩; wr_omega
              · have hseq : s = k := by wr_omega
                subst s
                rw [h1.1.mpr hsu]; wr_omega
          · rw [hone.2.1 u hu huV]
            exact ⟨fun _ => by obtain ⟨s, hs, hsu⟩ := (hvis u hu).mp huV; exact ⟨s, by wr_omega, hsu⟩,
              fun _ => by wr_omega⟩
        · intro u v hu
          rcases hr_all u.1 u.2 with huU | huV
          · have h1u := hone.2.2 u.1 u.2 huU
            have hu_eq : r1.2.1.getD u.1 (numV + nBlk) = r.1 := by
              by_contra hne
              have hnotR : ¬ G.Reachable ⟨k, by wr_omega⟩ u := fun hr => hne (h1u.1.mpr hr)
              have := h1u.2.mpr hnotR; wr_omega
            have hku : G.Reachable ⟨k, by wr_omega⟩ u := h1u.1.mp hu_eq
            rw [hu_eq]
            rcases hr_all v.1 v.2 with hvU | hvV
            · have h1v := hone.2.2 v.1 v.2 hvU
              constructor
              · intro heq; exact hku.symm.trans (h1v.1.mp heq.symm)
              · intro huv; exact (h1v.1.mpr (hku.trans huv)).symm
            · rw [hone.2.1 v.1 v.2 hvV]
              constructor
              · intro h; wr_omega
              · intro huv
                obtain ⟨s, hs, hsv⟩ := (hvis v.1 v.2).mp hvV
                have hsk : G.Reachable ⟨s, by wr_omega⟩ ⟨k, by wr_omega⟩ :=
                  hsv.trans (huv.symm.trans hku.symm)
                have := (hvis k (by wr_omega)).mpr ⟨s, hs, hsk⟩; wr_omega
          · rw [hone.2.1 u.1 u.2 huV]
            rcases hr_all v.1 v.2 with hvU | hvV
            · have h1v := hone.2.2 v.1 v.2 hvU
              constructor
              · intro heq
                by_cases hrv : G.Reachable ⟨k, by wr_omega⟩ v
                · rw [h1v.1.mpr hrv] at heq; wr_omega
                · rw [h1v.2.mpr hrv] at heq; wr_omega
              · intro huv
                obtain ⟨s, hs, hsu⟩ := (hvis u.1 u.2).mp huV
                have := (hvis v.1 v.2).mpr ⟨s, hs, hsu.trans huv⟩; wr_omega
            · rw [hone.2.1 v.1 v.2 hvV]
              exact heqR u v huV
        · intro cid hcid'
          by_cases hcr : cid = r.1
          · subst cid
            refine ⟨by rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_uL, hisU0]; exact hcid_lt),
              List.getElem_set_self], k, by wr_omega, (hone.2.2 k (by wr_omega) hkU).1.mpr (SimpleGraph.Reachable.refl _)⟩
          · have hlt_r : cid < r.1 := by wr_omega
            obtain ⟨hu1, s, hs, hsc⟩ := hcid_unb cid hlt_r
            refine ⟨?_, s, by wr_omega, (hone.2.1 s (by wr_omega) (by wr_omega)).trans hsc⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hr_uL, hisU0]; wr_omega),
              List.getElem_set_ne (Ne.symm hcr),
              ← List.getD_eq_getElem _ _ (by rw [hr_uL, hisU0]; wr_omega), hu1]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hkU]
        have hkV : r.2.1.getD k (numV + nBlk) < r.1 := by
          rcases hr_all k (by wr_omega) with h | h; exact absurd h hkU; exact h
        obtain ⟨s0, hs0, hs0k⟩ := (hvis k (by wr_omega)).mp hkV
        refine ⟨fun u hu => ?_, heqR, fun cid hcid' => by
          obtain ⟨hu1, s, hs, hsc⟩ := hcid_unb cid hcid'; exact ⟨hu1, s, by wr_omega, hsc⟩⟩
        rw [hvis u hu]; constructor
        · rintro ⟨s, hs, hsu⟩; exact ⟨s, by wr_omega, hsu⟩
        · rintro ⟨s, hs, hsu⟩
          by_cases hsk : s < k
          · exact ⟨s, hsk, hsu⟩
          · have hseq : s = k := by wr_omega
            subst s; exact ⟨s0, hs0, hs0k.trans hsu⟩
  -- Pass 2 invariant (`refGraftBfsBlkLoop`): every vertex remaining unvisited (`= numV + nBlk`) after Pass 1
  -- is an isolated blockage `numV + bIdx` (has NO neighbors at all in `G`!).
  wr_set r1 := refGraftBfsUnbLoop headL adjL (numV + nBlk) nBlk numV 0 (List.replicate (numV + nBlk) (numV + nBlk)) isUnb0 blkOf0 q0
  have hpr1 := refGraftBfsUnbLoop_props headL adjL numV nBlk hcsr isUnb0 blkOf0 q0 hqL numV le_rfl
  have hr1_card : r1.1 + refGraftUnvisCard r1.2.1 (numV + nBlk) ≤ numV + nBlk := hpr1.1
  have hr1_cL : r1.2.1.length = numV + nBlk := hpr1.2.1
  have hr1_uL : r1.2.2.1.length = isUnb0.length := hpr1.2.2.1
  have hr1_bL : r1.2.2.2.1.length = blkOf0.length := hpr1.2.2.2.1
  have hr1_visV : ∀ u < numV, r1.2.1.getD u (numV + nBlk) < r1.1 := hpr1.2.2.2.2.2.2.1
  have hr1_all : ∀ u < numV + nBlk, r1.2.1.getD u (numV + nBlk) = numV + nBlk ∨ r1.2.1.getD u (numV + nBlk) < r1.1 :=
    hpr1.2.2.2.2.2.2.2
  obtain ⟨hvis1, heqR1, hcid1⟩ := hUnb numV le_rfl
  have hisol : ∀ (bIdx : ℕ) (hbIdx : bIdx < nBlk), r1.2.1.getD (numV + bIdx) (numV + nBlk) = numV + nBlk →
      ∀ (v : Fin (numV + nBlk)), ¬ G.Adj ⟨numV + bIdx, by wr_omega⟩ v := by
    intro bIdx hbIdx hU v hadj
    by_cases hv : v.1 < numV
    · have hlt_r1 : r1.2.1.getD (numV + bIdx) (numV + nBlk) < r1.1 :=
        (hvis1 (numV + bIdx) (by wr_omega)).mpr ⟨v.1, hv, hadj.symm.reachable⟩
      wr_omega
    · exact hnoBlkBlk ⟨numV + bIdx, by wr_omega⟩ v (by dsimp only; wr_omega) (by wr_omega) hadj
  have hpr2 := refGraftBfsBlkLoop_props numV nBlk r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1
    hr1_cL hr1_card nBlk le_rfl
  obtain ⟨_, hvis_fin, _, heqR_fin, hcid_fin⟩ := refGraft_bfsBlk_spec G r1.1 r1.2.1 r1.2.2.1 r1.2.2.2.1
    hr1_card hr1_cL (hr1_uL.trans hisU0) (hr1_bL.trans hblk0) hr1_visV hr1_all heqR1 hcid1 hisol nBlk le_rfl
  dsimp only [refGraftBfsCompsModel]
  exact ⟨le_trans (Nat.le_add_right _ _) hpr2.1, hpr2.2.1, hpr2.2.2.1.trans (hr1_uL.trans hisU0),
    hpr2.2.2.2.trans (hr1_bL.trans hblk0), hvis_fin,
    fun u v => heqR_fin u v (hvis_fin u.1 u.2), hcid_fin⟩

end RefGraftBfsCompsBridge

end MinorDecomp.Dyn

