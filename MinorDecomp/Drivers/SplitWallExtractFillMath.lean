module

public import MinorDecomp.Drivers.SplitWallExtractProcs
public import MinorDecomp.Wram.Incidence
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Full Word-RAM wall-subdivision extraction (`SplitWallExtractAlgo`)

Composes the subroutines in `SplitWallExtractProcs` with `incBuild` (`MinorDecomp.Wram.Incidence`)
and `fill` (`WordRAM.Std.Array`) to implement deterministic `O(J.n + Q^2)`-time,
`O(J.n + Q^2)`-space, 100% block-preserving wall-subdivision extraction for **Lemma 5.1** (paper
Section 5):

Given a simple graph `J`, wall size `Q ≥ 2`, and a valid `RowWitness` `W_row` of a top-row-named
`grid (2 * Q) (2 * Q)` row `R`, `extractWall` produces an encoded `LabelledWall` `W` at `wOutPtr`
(`W.encode.length ≤ wallOutCap J.n Q`) satisfying `W.IsWall J Q`, pairwise disjoint connected full
rows `W.rowVerts i`, and `2 * Q - 2` pairwise disjoint connected columns meeting `Z` and every full
row of `W` (via `wall_of_branch_arms`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

/-! ## Section 0: Shared separation-logic and pure helper lemmas -/

lemma we_block_split_le {p a b : ℕ} (h : a ≤ b) :
    Assn.block p b = Assn.block p a * Assn.block (p + a) (b - a) := by
  have hba : b = a + (b - a) := by wr_omega
  conv_lhs => rw [hba]
  exact Assn.block_add p a (b - a)

lemma we_free_le_block (p n : ℕ) : Assn.free p n ≤ Assn.block p n :=
  Assn.list_le_block (List.length_replicate)

lemma we_incAssn_le_block (a : ℕ) {G : Graph} (hG : G.IsValid) :
    incAssn a (a + G.n + 1) (a + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block a (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq, ← adj_eq]
  have h1 : Assn.list a (offsets G.n (incNbrList G)) ≤ Assn.block a (G.n + 1) :=
    Assn.list_le_block (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (a + G.n + 1) (targets G.n (incNbrList G)) ≤
      Assn.block (a + (G.n + 1)) (G.m + G.m) := by
    rw [show a + (G.n + 1) = a + G.n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
  have h3 : Assn.list (a + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (a + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show a + (G.n + 1 + (G.m + G.m)) = a + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  have h12 : Assn.list a (offsets G.n (incNbrList G)) *
      Assn.list (a + G.n + 1) (targets G.n (incNbrList G)) ≤
      Assn.block a (G.n + 1 + (G.m + G.m)) :=
    (Assn.mul_le_mul_of_le h1 h2).trans (we_merge2 rfl rfl)
  exact (Assn.mul_le_mul_of_le h12 h3).trans (we_merge2 rfl rfl)

/-- Decode a stored arm from flat `pool` at offset `off` with `vLen` vertices and `vLen - 1` edges. -/
def decodePoolArm (pool : List ℕ) (off vLen : ℕ) : Path :=
  ⟨(pool.drop off).take vLen, (pool.drop (off + vLen)).take (vLen - 1)⟩

lemma decodePoolArm_eq_of_take_eq {p1 p2 : List ℕ} {lim off vLen : ℕ}
    (htake : p1.take lim = p2.take lim) (hbound : off + vLen + (vLen - 1) ≤ lim) :
    decodePoolArm p1 off vLen = decodePoolArm p2 off vLen := by
  have hsub : ∀ a len, a + len ≤ lim → (p1.drop a).take len = (p2.drop a).take len := by
    intro a len halen
    have h1 : (p1.drop a).take len = ((p1.take lim).drop a).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
    have h2 : (p2.drop a).take len = ((p2.take lim).drop a).take len := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
    rw [h1, h2, htake]
  simp only [decodePoolArm]
  congr 1
  · exact hsub off vLen (by wr_omega)
  · exact hsub (off + vLen) (vLen - 1) (by wr_omega)

/-! ## Section 1: Corner test and horizontal/vertical wall-edge recording -/

/-- Test whether `(i, j)` is one of the two trimmed corners of the elementary `Q × Q`-wall. -/
wram_def weIsCorner (Q, i, j) {
  res := 0
  g1 := Q + Q - 1
  if i == 0 {
    if j == g1 {
      res := 1
    }
  }
  if i == Q - 1 {
    qh := Q / 2
    if Q == qh + qh {
      if j == g1 {
        res := 1
      }
    } else {
      if j == 0 {
        res := 1
      }
    }
  }
  return res
}

/-- Specification of `weIsCorner`. -/
def weIsCornerSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (Q, i, j) args =>
    ⌜args = [Q, i, j] ∧ 2 ≤ Q ∧ 2 * Q < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun (Q, i, j) args ret =>
    ⌜args = [Q, i, j] ∧ ret = if isElemWallCorner Q Q i j then 1 else 0⌝

theorem weIsCorner_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some weIsCorner) :
    Meets w p f ((weIsCornerSpec w).withCost fun _ _ => 70) := by
  sep_enter ⟨Q, i, j⟩ with hQ h2Q hw1
  have hQeven : Q = Q / 2 + Q / 2 ↔ Q % 2 = 0 := by wr_omega
  sep_step; sep_step with hg1; subst hg1 -- res := 0; g1 := Q + Q - 1
  sep_step -- if i == 0
  · sep_step -- if j == g1
    · sep_step -- res := 1
      sep_step -- if i == Q - 1 (then-branch closed automatically since i = 0 ∧ 2 ≤ Q)
      sep_run
      have : isElemWallCorner Q Q i j = true := by
        unfold isElemWallCorner; simp [hcond, show j = 2 * Q - 1 by wr_omega]
      simp [this]
    · sep_step -- if i == Q - 1 (then-branch closed automatically)
      sep_run
      have : isElemWallCorner Q Q i j = false := by
        unfold isElemWallCorner; simp [hcond, show j ≠ 2 * Q - 1 by wr_omega, show ¬ (0 = Q - 1) by wr_omega]
      simp [this]
  · sep_run -- if i == Q - 1 and all nested branches
    · have hm : Q % 2 = 0 := hQeven.mp hcond_2
      have : isElemWallCorner Q Q i j = true := by
        unfold isElemWallCorner; simp [hcond_1, hm, show j = 2 * Q - 1 by wr_omega]
      simp [this]
    · have hm : Q % 2 = 0 := hQeven.mp hcond_2
      have : isElemWallCorner Q Q i j = false := by
        unfold isElemWallCorner; simp [hcond_1, hm, show j ≠ 2 * Q - 1 by wr_omega]
      simp [this]
    · have hm : Q % 2 ≠ 0 := fun h => hcond_2 (hQeven.mpr h)
      have : isElemWallCorner Q Q i j = true := by
        unfold isElemWallCorner; simp [hcond_1, hm, hcond_3]
      simp [this]
    · have hm : Q % 2 ≠ 0 := fun h => hcond_2 (hQeven.mpr h)
      have : isElemWallCorner Q Q i j = false := by
        unfold isElemWallCorner; simp [hcond_1, hm, hcond_3, show Q - 1 ≠ 0 by wr_omega]
      simp [this]
    · have : isElemWallCorner Q Q i j = false := by
        unfold isElemWallCorner; simp [hcond, hcond_1]
      simp [this]

/-- Wall edge indices `< k` incident to branch `u`. -/
def weIncList (Q k u : ℕ) : List ℕ :=
  (List.range k).filter fun idx =>
    ((elemWallEdgePairs Q).getD idx (0, 0)).1 == u ||
    ((elemWallEdgePairs Q).getD idx (0, 0)).2 == u

lemma weIncList_succ (Q k u : ℕ) :
    weIncList Q (k + 1) u =
      weIncList Q k u ++
        (if ((elemWallEdgePairs Q).getD k (0, 0)).1 = u ∨
            ((elemWallEdgePairs Q).getD k (0, 0)).2 = u then [k] else []) := by
  unfold weIncList
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.or_eq_true, beq_iff_eq]

lemma weIncList_nodup (Q k u : ℕ) : (weIncList Q k u).Nodup :=
  List.nodup_range.filter _

lemma weIncList_length_le_three {Q : ℕ} (hQ : 2 ≤ Q) {k : ℕ}
    (hk : k ≤ (elemWallEdgePairs Q).length) (u : ℕ) :
    (weIncList Q k u).length ≤ 3 := by
  have hdeg := elemWall_deg_le_three hQ u
  have hle_full : (weIncList Q k u).length ≤ (weIncList Q (elemWallEdgePairs Q).length u).length := by
    have hsplit : List.range (elemWallEdgePairs Q).length =
        List.range k ++ (List.range ((elemWallEdgePairs Q).length - k)).map (k + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hk]
    unfold weIncList
    rw [hsplit, List.filter_append, List.length_append]
    wr_omega
  have hfull_eq : (weIncList Q (elemWallEdgePairs Q).length u).length =
      ((List.finRange (elemWallEdgePairs Q).length).filter fun e =>
        (elemWallEdgePairs Q)[e].1 == u || (elemWallEdgePairs Q)[e].2 == u).length := by
    unfold weIncList
    have hmap : List.range (elemWallEdgePairs Q).length =
        (List.finRange (elemWallEdgePairs Q).length).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    rw [hmap, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [Function.comp_def, Fin.getElem_fin, we_getD_lt e.2]
  wr_omega

/-- Edge-recording invariant after recording the first `k` edges of `elemWallEdgePairs Q`. -/
def WallEdgeRecInv (J : Graph) (W_row : RowWitness) (Q k : ℕ)
    (st : WeIncState) (joinIds : List ℕ) (c1Of c2Of : ℕ → ℕ) : Prop :=
  k ≤ (elemWallEdgePairs Q).length ∧
  st.incCnt.length = 2 * Q * Q ∧
  st.incE.length = 3 * (2 * Q * Q) ∧
  st.incSide.length = 3 * (2 * Q * Q) ∧
  st.incC.length = 3 * (2 * Q * Q) ∧
  joinIds.length = 3 * Q * Q ∧
  (∀ u < 2 * Q * Q, st.incCnt.getD u 0 = (weIncList Q k u).length) ∧
  (∀ u < 2 * Q * Q, ∀ r (hr : r < (weIncList Q k u).length),
    let idx := (weIncList Q k u)[r]'hr
    let uv := (elemWallEdgePairs Q).getD idx (0, 0)
    st.incE.getD (3 * u + r) 0 = idx ∧
    st.incSide.getD (3 * u + r) 0 = (if uv.1 = u then 0 else 1) ∧
    st.incC.getD (3 * u + r) 0 = (if uv.1 = u then c1Of idx else c2Of idx)) ∧
  (∀ idx < k,
    let uv := (elemWallEdgePairs Q).getD idx (0, 0)
    ∃ hjm : joinIds.getD idx 0 < J.m,
      c1Of idx < J.n ∧ c2Of idx < J.n ∧
      c1Of idx ∈ W_row.branches.getD uv.1 [] ∧
      c2Of idx ∈ W_row.branches.getD uv.2 [] ∧
      Joins (J.edge ⟨joinIds.getD idx 0, hjm⟩) (c1Of idx) (c2Of idx))

lemma wallEdgeRecInv_step {J : Graph} {W_row : RowWitness} {Q k u v jEid c1 c2 : ℕ}
    (hQ : 2 ≤ Q) {st : WeIncState} {joinIds : List ℕ} {c1Of c2Of : ℕ → ℕ}
    (hinv : WallEdgeRecInv J W_row Q k st joinIds c1Of c2Of)
    (hk : k < (elemWallEdgePairs Q).length)
    (huv : (elemWallEdgePairs Q)[k]'hk = (u, v))
    (hjEid : jEid < J.m) (hc1 : c1 < J.n) (hc2 : c2 < J.n)
    (hc1B : c1 ∈ W_row.branches.getD u []) (hc2B : c2 ∈ W_row.branches.getD v [])
    (hjo : Joins (J.edges.getD jEid (0, 0)) c1 c2) :
    let cu := st.incCnt.getD u 0
    let cv := st.incCnt.getD v 0
    let su := 3 * u + cu
    let sv := 3 * v + cv
    let st' : WeIncState :=
      ⟨(st.incCnt.set u (cu + 1)).set v (cv + 1),
       (st.incE.set su k).set sv k,
       (st.incSide.set su 0).set sv 1,
       (st.incC.set su c1).set sv c2⟩
    let c1Of' : ℕ → ℕ := fun idx => if idx = k then c1 else c1Of idx
    let c2Of' : ℕ → ℕ := fun idx => if idx = k then c2 else c2Of idx
    u < 2 * Q * Q ∧ v < 2 * Q * Q ∧ u ≠ v ∧ cu < 3 ∧ cv < 3 ∧
    WallEdgeRecInv J W_row Q (k + 1) st' (joinIds.set k jEid) c1Of' c2Of' := by
  rcases hinv with ⟨hk_le, hcntL, heL, hsdL, hcL, hjL, hcnt_eq, hslots, hdone⟩
  have huv_lt := elemWallEdgePairs_lt_2QQ ⟨k, hk⟩
  simp only [Fin.getElem_fin] at huv_lt
  have huv_ne : u ≠ v := by
    have hlt := elemWallEdgePairs_lt (List.getElem_mem hk)
    rw [huv] at hlt; wr_omega
  have hu_lt : u < 2 * Q * Q := by have h := huv_lt.1; rw [huv] at h; exact h
  have hv_lt : v < 2 * Q * Q := by have h := huv_lt.2; rw [huv] at h; exact h
  have huv_getD : (elemWallEdgePairs Q).getD k (0, 0) = (u, v) := (we_getD_lt hk).trans huv
  have hinc_u : weIncList Q (k + 1) u = weIncList Q k u ++ [k] := by
    rw [weIncList_succ, huv_getD]; simp
  have hinc_v : weIncList Q (k + 1) v = weIncList Q k v ++ [k] := by
    rw [weIncList_succ, huv_getD]; simp
  have hcu_lt : st.incCnt.getD u 0 < 3 := by
    rw [hcnt_eq u hu_lt]
    have h3 := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) u
    rw [hinc_u, List.length_append] at h3; simp at h3; wr_omega
  have hcv_lt : st.incCnt.getD v 0 < 3 := by
    rw [hcnt_eq v hv_lt]
    have h3 := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) v
    rw [hinc_v, List.length_append] at h3; simp at h3; wr_omega
  have hk_3QQ : k < 3 * Q * Q := lt_of_lt_of_le hk (elemWallEdgePairs_length_le_3QQ Q)
  refine ⟨hu_lt, hv_lt, huv_ne, hcu_lt, hcv_lt,
    by wr_omega, by simp [hcntL], by simp [heL], by simp [hsdL], by simp [hcL], by simp [hjL],
    ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwu : w = u
    · subst w
      rw [hinc_u, List.length_append, List.length_singleton,
        we_getD_lt (by simp [hcntL]; exact hw),
        List.getElem_set_ne huv_ne.symm, List.getElem_set_self, hcnt_eq u hu_lt]
    · by_cases hwv : w = v
      · subst w
        rw [hinc_v, List.length_append, List.length_singleton,
          we_getD_lt (by simp [hcntL]; exact hw), List.getElem_set_self, hcnt_eq v hv_lt]
      · have hinc_w : weIncList Q (k + 1) w = weIncList Q k w := by
          rw [weIncList_succ, huv_getD]; simp [Ne.symm hwu, Ne.symm hwv]
        rw [hinc_w, we_getD_lt (by simp [hcntL]; exact hw),
          List.getElem_set_ne (Ne.symm hwv), List.getElem_set_ne (Ne.symm hwu),
          ← we_getD_lt (by wr_omega : w < st.incCnt.length), hcnt_eq w hw]
  · intro w hw r hr
    have h3_lt : 3 * w + r < 3 * (2 * Q * Q) := by
      have h3 := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) w
      wr_omega
    by_cases hwu : w = u
    · subst w
      have hne_sv : 3 * v + st.incCnt.getD v 0 ≠ 3 * u + r := by
        have := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) u
        wr_omega
      by_cases hrl : r < (weIncList Q k u).length
      · have hidx_eq : (weIncList Q (k + 1) u)[r]'hr = (weIncList Q k u)[r]'hrl := by
          simp only [hinc_u, List.getElem_append_left hrl]
        have hidx_lt : (weIncList Q k u)[r]'hrl < k := by
          have hm : (weIncList Q k u)[r]'hrl ∈ weIncList Q k u := List.getElem_mem hrl
          exact List.mem_range.mp (List.mem_filter.mp hm).1
        have hne_su : 3 * u + st.incCnt.getD u 0 ≠ 3 * u + r := by
          rw [hcnt_eq u hu_lt]; wr_omega
        have hsl := hslots u hu_lt r hrl
        dsimp only at hsl ⊢
        rw [hidx_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [we_getD_lt (by simp [heL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * u + r < st.incE.length)]
          exact hsl.1
        · rw [we_getD_lt (by simp [hsdL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * u + r < st.incSide.length)]
          exact hsl.2.1
        · rw [we_getD_lt (by simp [hcL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * u + r < st.incC.length)]
          have hne_k : (weIncList Q k u)[r]'hrl ≠ k := by wr_omega
          simpa [hne_k] using hsl.2.2
      · have hr_eq : r = st.incCnt.getD u 0 := by
          rw [hinc_u, List.length_append, List.length_singleton] at hr
          rw [hcnt_eq u hu_lt]; wr_omega
        have hidx_eq : (weIncList Q (k + 1) u)[r]'hr = k := by
          simp only [hinc_u, List.getElem_append_right (by wr_omega : (weIncList Q k u).length ≤ r)]
          have h0 : r - (weIncList Q k u).length = 0 := by rw [hr_eq, hcnt_eq u hu_lt]; wr_omega
          simp [h0]
        dsimp only
        rw [hidx_eq, huv_getD, hr_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [we_getD_lt (by rw [List.length_set, List.length_set, heL]; wr_omega), List.getElem_set_ne (by wr_omega), List.getElem_set_self]
        · rw [we_getD_lt (by rw [List.length_set, List.length_set, hsdL]; wr_omega), List.getElem_set_ne (by wr_omega), List.getElem_set_self]; simp
        · rw [we_getD_lt (by rw [List.length_set, List.length_set, hcL]; wr_omega), List.getElem_set_ne (by wr_omega), List.getElem_set_self]; simp
    · by_cases hwv : w = v
      · subst w
        have hne_su : 3 * u + st.incCnt.getD u 0 ≠ 3 * v + r := by
          have := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) v
          wr_omega
        by_cases hrl : r < (weIncList Q k v).length
        · have hidx_eq : (weIncList Q (k + 1) v)[r]'hr = (weIncList Q k v)[r]'hrl := by
            simp only [hinc_v, List.getElem_append_left hrl]
          have hidx_lt : (weIncList Q k v)[r]'hrl < k := by
            have hm : (weIncList Q k v)[r]'hrl ∈ weIncList Q k v := List.getElem_mem hrl
            exact List.mem_range.mp (List.mem_filter.mp hm).1
          have hne_sv : 3 * v + st.incCnt.getD v 0 ≠ 3 * v + r := by
            rw [hcnt_eq v hv_lt]; wr_omega
          have hsl := hslots v hv_lt r hrl
          dsimp only at hsl ⊢
          rw [hidx_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [we_getD_lt (by simp [heL]; wr_omega), List.getElem_set_ne hne_sv,
              List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * v + r < st.incE.length)]
            exact hsl.1
          · rw [we_getD_lt (by simp [hsdL]; wr_omega), List.getElem_set_ne hne_sv,
              List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * v + r < st.incSide.length)]
            exact hsl.2.1
          · rw [we_getD_lt (by simp [hcL]; wr_omega), List.getElem_set_ne hne_sv,
              List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * v + r < st.incC.length)]
            have hne_k : (weIncList Q k v)[r]'hrl ≠ k := by wr_omega
            simpa [hne_k] using hsl.2.2
        · have hr_eq : r = st.incCnt.getD v 0 := by
            rw [hinc_v, List.length_append, List.length_singleton] at hr
            rw [hcnt_eq v hv_lt]; wr_omega
          have hidx_eq : (weIncList Q (k + 1) v)[r]'hr = k := by
            simp only [hinc_v, List.getElem_append_right (by wr_omega : (weIncList Q k v).length ≤ r)]
            have h0 : r - (weIncList Q k v).length = 0 := by rw [hr_eq, hcnt_eq v hv_lt]; wr_omega
            simp [h0]
          dsimp only
          rw [hidx_eq, huv_getD, hr_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [we_getD_lt (by rw [List.length_set, List.length_set, heL]; wr_omega), List.getElem_set_self]
          · rw [we_getD_lt (by rw [List.length_set, List.length_set, hsdL]; wr_omega), List.getElem_set_self]; simp [huv_ne]
          · rw [we_getD_lt (by rw [List.length_set, List.length_set, hcL]; wr_omega), List.getElem_set_self]; simp [huv_ne]
      · have hinc_w : weIncList Q (k + 1) w = weIncList Q k w := by
          rw [weIncList_succ, huv_getD]; simp [Ne.symm hwu, Ne.symm hwv]
        have hrl : r < (weIncList Q k w).length := by rwa [← hinc_w]
        have hidx_eq : (weIncList Q (k + 1) w)[r]'hr = (weIncList Q k w)[r]'hrl := by
          simp only [hinc_w]
        have hidx_lt : (weIncList Q k w)[r]'hrl < k := by
          have hm : (weIncList Q k w)[r]'hrl ∈ weIncList Q k w := List.getElem_mem hrl
          exact List.mem_range.mp (List.mem_filter.mp hm).1
        have hne_su : 3 * u + st.incCnt.getD u 0 ≠ 3 * w + r := by
          have := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) w
          wr_omega
        have hne_sv : 3 * v + st.incCnt.getD v 0 ≠ 3 * w + r := by
          have := weIncList_length_le_three hQ (by wr_omega : k + 1 ≤ (elemWallEdgePairs Q).length) w
          wr_omega
        have hsl := hslots w hw r hrl
        dsimp only at hsl ⊢
        rw [hidx_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [we_getD_lt (by simp [heL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * w + r < st.incE.length)]
          exact hsl.1
        · rw [we_getD_lt (by simp [hsdL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * w + r < st.incSide.length)]
          exact hsl.2.1
        · rw [we_getD_lt (by simp [hcL]; wr_omega), List.getElem_set_ne hne_sv,
            List.getElem_set_ne hne_su, ← we_getD_lt (by wr_omega : 3 * w + r < st.incC.length)]
          have hne_k : (weIncList Q k w)[r]'hrl ≠ k := by wr_omega
          simpa [hne_k] using hsl.2.2
  · intro idx hidx
    by_cases hik : idx = k
    · subst idx
      dsimp only
      rw [huv_getD, we_getD_lt (by simp [hjL]; exact hk_3QQ), List.getElem_set_self]
      refine ⟨hjEid, by simpa using hc1, by simpa using hc2,
        by simpa using hc1B, by simpa using hc2B, ?_⟩
      simp only [↓reduceIte, Graph.edge]
      rwa [← we_getD_lt hjEid]
    · have hne : idx ≠ k := hik
      obtain ⟨hjm, h1, h2, h3, h4, h5⟩ := hdone idx (by wr_omega)
      have hget : (joinIds.set k jEid).getD idx 0 = joinIds.getD idx 0 := by
        rw [we_getD_lt (by simp [hjL]; wr_omega), List.getElem_set_ne (Ne.symm hne),
          ← we_getD_lt (by wr_omega : idx < joinIds.length)]
      dsimp only
      refine ⟨by rwa [hget], by simpa [hne] using h1, by simpa [hne] using h2,
        by simpa [hne] using h3, by simpa [hne] using h4, ?_⟩
      simp only [hne, ↓reduceIte]
      convert h5 using 2
      exact Fin.ext hget

/-- Horizontal wall edges in row `i` up to column `j`. -/
def weHorizRow (Q i j : ℕ) : List (ℕ × ℕ) :=
  (List.range j).filterMap fun j' =>
    if !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q i (j' + 1) then
      some (gridVertex (2 * Q) i j', gridVertex (2 * Q) i (j' + 1))
    else none

/-- Horizontal wall edges in rows `0 .. i - 1`. -/
def weHorizPrefix (Q i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun i' => weHorizRow Q i' (2 * Q - 1)

/-- Vertical wall edges in row `i` up to column `j`. -/
def weVertRow (Q i j : ℕ) : List (ℕ × ℕ) :=
  (List.range j).filterMap fun j' =>
    if i % 2 == j' % 2 && !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q (i + 1) j' then
      some (gridVertex (2 * Q) i j', gridVertex (2 * Q) (i + 1) j')
    else none

/-- Vertical wall edges in rows `0 .. i - 1`. -/
def weVertPrefix (Q i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun i' => weVertRow Q i' (2 * Q)

lemma weHorizRow_succ (Q i j : ℕ) :
    weHorizRow Q i (j + 1) =
      weHorizRow Q i j ++
        (if !isElemWallCorner Q Q i j && !isElemWallCorner Q Q i (j + 1) then
          [(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))] else []) := by
  unfold weHorizRow
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

lemma weHorizPrefix_succ (Q i : ℕ) :
    weHorizPrefix Q (i + 1) = weHorizPrefix Q i ++ weHorizRow Q i (2 * Q - 1) := by
  unfold weHorizPrefix
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

lemma weHorizPrefix_full (Q : ℕ) : weHorizPrefix Q Q = elemWallHorizEdges Q := rfl

lemma weHorizRow_getElem {Q i j : ℕ} (hi : i < Q) (hj : j < 2 * Q - 1)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q i (j + 1) = false) :
    let k := (weHorizPrefix Q i).length + (weHorizRow Q i j).length
    ∃ hk : k < (elemWallEdgePairs Q).length,
      (elemWallEdgePairs Q)[k]'hk = (gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1)) := by
  have hpref : weHorizPrefix Q i ++ weHorizRow Q i (j + 1) <+: elemWallEdgePairs Q := by
    rw [elemWallEdgePairs_eq_append, ← weHorizPrefix_full]
    have h1 : List.range Q = List.range i ++ i :: (List.range (Q - (i + 1))).map (i + 1 + ·) := by
      have hQ1 : Q = i + (1 + (Q - (i + 1))) := by wr_omega
      conv_lhs => rw [hQ1, List.range_add, List.range_add]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    have h2 : List.range (2 * Q - 1) =
        List.range (j + 1) ++ (List.range (2 * Q - 1 - (j + 1))).map (j + 1 + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le (by wr_omega)]
    unfold weHorizPrefix
    rw [h1, List.flatMap_append, List.flatMap_cons]
    conv_rhs =>
      rw [show weHorizRow Q i (2 * Q - 1) =
        weHorizRow Q i (j + 1) ++
          ((List.range (2 * Q - 1 - (j + 1))).map (j + 1 + ·)).filterMap fun j' =>
            if !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q i (j' + 1) then
              some (gridVertex (2 * Q) i j', gridVertex (2 * Q) i (j' + 1))
            else none by
        unfold weHorizRow; rw [h2, List.filterMap_append]]
    exact ⟨(((List.range (2 * Q - 1 - (j + 1))).map (j + 1 + ·)).filterMap fun j' =>
      if !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q i (j' + 1) then
        some (gridVertex (2 * Q) i j', gridVertex (2 * Q) i (j' + 1))
      else none) ++
      ((List.range (Q - (i + 1))).map (i + 1 + ·)).flatMap (fun i' => weHorizRow Q i' (2 * Q - 1)) ++
      elemWallVertEdges Q, by simp only [List.append_assoc]⟩
  obtain ⟨rest, hrest⟩ := hpref
  rw [weHorizRow_succ, hc1, hc2] at hrest
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, List.append_assoc, List.singleton_append] at hrest
  have hk : (weHorizPrefix Q i).length + (weHorizRow Q i j).length < (elemWallEdgePairs Q).length := by
    rw [← hrest, List.length_append, List.length_append, List.length_cons]; wr_omega
  refine ⟨hk, ?_⟩
  have h1 : (elemWallEdgePairs Q)[(weHorizPrefix Q i).length + (weHorizRow Q i j).length]'hk =
      ((weHorizPrefix Q i ++ weHorizRow Q i j) ++
        (gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1)) :: rest)[
        (weHorizPrefix Q i ++ weHorizRow Q i j).length]'(by simp) := by
    congr 1
    · rw [← hrest, List.append_assoc]
    · simp
  rw [h1, List.getElem_append_right (le_refl _)]
  simp

lemma weVertRow_succ (Q i j : ℕ) :
    weVertRow Q i (j + 1) =
      weVertRow Q i j ++
        (if i % 2 == j % 2 && !isElemWallCorner Q Q i j && !isElemWallCorner Q Q (i + 1) j then
          [(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)] else []) := by
  unfold weVertRow
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

lemma weVertPrefix_succ (Q i : ℕ) :
    weVertPrefix Q (i + 1) = weVertPrefix Q i ++ weVertRow Q i (2 * Q) := by
  unfold weVertPrefix
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

lemma weVertPrefix_full (Q : ℕ) : weVertPrefix Q (Q - 1) = elemWallVertEdges Q := rfl

lemma weVertRow_getElem {Q i j : ℕ} (hi : i < Q - 1) (hj : j < 2 * Q) (hpar : i % 2 = j % 2)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q (i + 1) j = false) :
    let k := (elemWallHorizEdges Q).length + (weVertPrefix Q i).length + (weVertRow Q i j).length
    ∃ hk : k < (elemWallEdgePairs Q).length,
      (elemWallEdgePairs Q)[k]'hk = (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j) := by
  have hpref : elemWallHorizEdges Q ++ weVertPrefix Q i ++ weVertRow Q i (j + 1) <+:
      elemWallEdgePairs Q := by
    rw [elemWallEdgePairs_eq_append, ← weVertPrefix_full]
    have h1 : List.range (Q - 1) =
        List.range i ++ i :: (List.range (Q - 1 - (i + 1))).map (i + 1 + ·) := by
      have hQ1 : Q - 1 = i + (1 + (Q - 1 - (i + 1))) := by wr_omega
      conv_lhs => rw [hQ1, List.range_add, List.range_add]
      simp [List.map_map, Function.comp_def, Nat.add_assoc]
    have h2 : List.range (2 * Q) =
        List.range (j + 1) ++ (List.range (2 * Q - (j + 1))).map (j + 1 + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le (by wr_omega)]
    unfold weVertPrefix
    rw [h1, List.flatMap_append, List.flatMap_cons]
    conv_rhs =>
      rw [show weVertRow Q i (2 * Q) =
        weVertRow Q i (j + 1) ++
          ((List.range (2 * Q - (j + 1))).map (j + 1 + ·)).filterMap fun j' =>
            if i % 2 == j' % 2 && !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q (i + 1) j' then
              some (gridVertex (2 * Q) i j', gridVertex (2 * Q) (i + 1) j')
            else none by
        unfold weVertRow; rw [h2, List.filterMap_append]]
    exact ⟨(((List.range (2 * Q - (j + 1))).map (j + 1 + ·)).filterMap fun j' =>
      if i % 2 == j' % 2 && !isElemWallCorner Q Q i j' && !isElemWallCorner Q Q (i + 1) j' then
        some (gridVertex (2 * Q) i j', gridVertex (2 * Q) (i + 1) j')
      else none) ++
      ((List.range (Q - 1 - (i + 1))).map (i + 1 + ·)).flatMap (fun i' => weVertRow Q i' (2 * Q)),
      by simp only [List.append_assoc]⟩
  obtain ⟨rest, hrest⟩ := hpref
  rw [weVertRow_succ, show (i % 2 == j % 2) = true from beq_iff_eq.mpr hpar, hc1, hc2] at hrest
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, List.append_assoc, List.singleton_append] at hrest
  have hk : (elemWallHorizEdges Q).length + (weVertPrefix Q i).length + (weVertRow Q i j).length <
      (elemWallEdgePairs Q).length := by
    rw [← hrest, List.length_append, List.length_append, List.length_append, List.length_cons]; wr_omega
  refine ⟨hk, ?_⟩
  have h1 : (elemWallEdgePairs Q)[(elemWallHorizEdges Q).length + (weVertPrefix Q i).length +
        (weVertRow Q i j).length]'hk =
      ((elemWallHorizEdges Q ++ weVertPrefix Q i ++ weVertRow Q i j) ++
        (gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j) :: rest)[
        (elemWallHorizEdges Q ++ weVertPrefix Q i ++ weVertRow Q i j).length]'(by simp) := by
    congr 1
    · rw [← hrest, List.append_assoc, List.append_assoc]
    · simp [List.length_append, Nat.add_assoc]
  rw [h1, List.getElem_append_right (le_refl _)]
  simp

/-- Shared read-only bundle for `weFillHorizRow` / `weFillHoriz` / `weFillVertRow` / `weFillVert`. -/
structure WeFillBase where
  J : Graph
  Z : List ℕ
  R : ConcreteRow
  W_row : RowWitness
  Q : ℕ
  bo : List ℕ

/-- Validity precondition on `WeFillBase`. -/
def WeFillBase.Valid (w : ℕ) (b : WeFillBase) : Prop :=
  b.J.IsSimple ∧ 2 ≤ b.Q ∧ b.R.graph = grid (2 * b.Q) (2 * b.Q) ∧
  b.W_row.IsValid b.J b.Z b.R ∧
  b.bo.length = b.J.n ∧
  (∀ v < b.J.n, ∀ u < 2 * b.Q * b.Q, v ∈ b.W_row.branches.getD u [] → b.bo.getD v 0 = u) ∧
  (∀ v < b.J.n, (∀ u < 2 * b.Q * b.Q, v ∉ b.W_row.branches.getD u []) → b.bo.getD v 0 = 4 * b.Q * b.Q) ∧
  8 * b.Q * b.Q < 2 ^ w

lemma we_join_edge_valid {w : ℕ} {b : WeFillBase} (hb : b.Valid w)
    {gIdx u v : ℕ} (hg : gIdx < (grid (2 * b.Q) (2 * b.Q)).m)
    (he : (grid (2 * b.Q) (2 * b.Q)).edges.getD gIdx (0, 0) = (u, v))
    (hu : u < 2 * b.Q * b.Q) (hv : v < 2 * b.Q * b.Q) :
    gIdx < b.W_row.joinEdges.length ∧
    b.W_row.joinEdges.getD gIdx 0 < b.J.m ∧
    let e := b.J.edges.getD (b.W_row.joinEdges.getD gIdx 0) (0, 0)
    ((b.bo.getD e.1 0 = u ∧ b.bo.getD e.2 0 = v) ∨
     (b.bo.getD e.1 0 = v ∧ b.bo.getD e.2 0 = u)) := by
  rcases hb with ⟨hJ, hQ, hRg, hW, hboL, hboIn, _, _⟩
  have hgR : gIdx < b.R.graph.m := by rw [hRg]; exact hg
  have hjLen : b.W_row.joinEdges.length = b.R.graph.m := hW.2.2.1
  obtain ⟨hjm, a, ha, c, hc, hjo⟩ := hW.2.2.2.2.2 ⟨gIdx, hgR⟩
  have hRe : b.R.graph.edge ⟨gIdx, hgR⟩ = (u, v) := by
    unfold Graph.edge
    rw [← we_getD_lt hgR, hRg, he]
  rw [hRe] at ha hc
  dsimp only at ha hc
  have hRn : b.R.graph.n = (2 * b.Q) * (2 * b.Q) := by rw [hRg]; rfl
  have ha_lt : a < b.J.n := (hW.2.2.2.1 u (by rw [hRn]; wr_nlinarith)).2.1 a ha
  have hc_lt : c < b.J.n := (hW.2.2.2.1 v (by rw [hRn]; wr_nlinarith)).2.1 c hc
  have hboa : b.bo.getD a 0 = u := hboIn a ha_lt u hu (List.mem_toFinset.mp ha)
  have hboc : b.bo.getD c 0 = v := hboIn c hc_lt v hv (List.mem_toFinset.mp hc)
  refine ⟨by wr_omega, hjm, ?_⟩
  have hJe : b.J.edge ⟨b.W_row.joinEdges.getD gIdx 0, hjm⟩ =
      b.J.edges.getD (b.W_row.joinEdges.getD gIdx 0) (0, 0) := by
    unfold Graph.edge; exact (we_getD_lt hjm).symm
  rw [hJe] at hjo
  rcases hjo with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; exact ⟨hboa, hboc⟩
  · right; rw [h1, h2]; exact ⟨hboc, hboa⟩

lemma we_mem_branch_of_bo {w : ℕ} {b : WeFillBase} (hb : b.Valid w)
    {v u : ℕ} (hv : v < b.J.n) (hu : u < 2 * b.Q * b.Q) (hbo : b.bo.getD v 0 = u) :
    v ∈ b.W_row.branches.getD u [] := by
  rcases hb with ⟨_, hQ, hRg, hW, _, hboIn, hboOut, _⟩
  by_contra hnot
  by_cases hex : ∃ u' < 2 * b.Q * b.Q, v ∈ b.W_row.branches.getD u' []
  · rcases hex with ⟨u', hu', hmem⟩
    have h1 := hboIn v hv u' hu' hmem
    have heq : u = u' := by wr_omega
    exact hnot (heq ▸ hmem)
  · push Not at hex
    have h1 := hboOut v hv hex
    wr_nlinarith


end MinorDecomp
