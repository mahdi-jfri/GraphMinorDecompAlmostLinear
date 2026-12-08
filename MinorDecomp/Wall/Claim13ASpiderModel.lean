module

public import MinorDecomp.Wall.Claim13AEscapeAlgo
public import MinorDecomp.Wall.Claim13ASpiderMath
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Concrete Spider-Forest Model for Claim 13.A (`[RS95, (9.4)]`)

This file bridges the explicit ray-list spider-forest representation manipulated by our Word-RAM
procedures (`Claim13ASpiderAlgo.lean`) with the abstract `GM13.PartialSpiderForest` and
`IsLocallyMinimal` machinery (`Claim13ASpiderMath.lean`):

1. `swapPop`: O(1) swap-with-last list deletion and its indexing/membership/nodup lemmas.
2. `IsOffWallPath`, `IsOffWallHPath`, `IsOffWallRay`, and `offWallPath_to_gmGraph`: lifts any
   simple vertex list `L` in `offWallGraph G we mz` to a `GraphMinor` path subgraph `P ≤ G'`
   disjoint from `E(H_drawn)` whose vertices are `{v | v ∈ L}` and all lie outside `Z`.
3. `RawSpider` (`two` / `many`), `RawForestValid`, and `RawForestLocalMin`: concrete ray-list
   forest representation, with direct local-minimality consequences (`spider_has_leaf_outside`,
   `no_inside_vert_of_uncovered`, `all_leaves_unique_subwall_of_three`).
4. `rawForest_exists_escape_of_uncovered` and the 4 pure extension cases (`rawForestCase1`–`4`)
   plus the 2 pure pruning operations (`rawForestEraseSpider`, `rawForestEraseLeaf`).
5. `rawForest_sound_and_complete`: once `F` is valid and locally minimal covering all `k` spaced
   subwalls and `G` is `K_p`-minor-free, either some spider has `≥ l` leaves (returning its center)
   or some leaf vertex `v` belongs to `≥ l` spiders (returning `v`), and in both cases
   `v < G.n ∧ v ∉ Z ∧ ∃ S, IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S v`.
-/

@[expose] public section

open Set Function Classical
open GraphMinor GraphMinor.GM09 GraphMinor.GM13 GraphMinor.GM16

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

/-! ## 1. `swapPop` helper for O(1) array deletion -/

/-- Delete index `idx` from `xs` by moving the last element into slot `idx` and dropping the tail. -/
def swapPop {α : Type*} [Inhabited α] (xs : List α) (idx : ℕ) : List α :=
  if idx + 1 < xs.length then
    (xs.set idx (xs.getD (xs.length - 1) default)).dropLast
  else
    xs.dropLast

lemma swapPop_length {α : Type*} [Inhabited α] (xs : List α) (idx : ℕ) :
    (swapPop xs idx).length = xs.length - 1 := by
  unfold swapPop
  split_ifs <;> simp

lemma swapPop_getElem_of_ne {α : Type*} [Inhabited α] {xs : List α} {idx j : ℕ}
    (hidx : idx < xs.length) (hj : j < xs.length - 1) (hne : j ≠ idx) :
    (swapPop xs idx)[j]'(by rw [swapPop_length]; wr_omega) = xs[j]'(by wr_omega) := by
  unfold swapPop
  split_ifs with hlt
  · rw [List.getElem_dropLast, List.getElem_set_ne hne.symm]
  · rw [List.getElem_dropLast]

lemma swapPop_getElem_self {α : Type*} [Inhabited α] {xs : List α} {idx : ℕ}
    (hlt : idx + 1 < xs.length) :
    (swapPop xs idx)[idx]'(by rw [swapPop_length]; wr_omega) = xs[xs.length - 1]'(by wr_omega) := by
  unfold swapPop
  simp only [hlt, ↓reduceIte]
  rw [List.getElem_dropLast, List.getElem_set_self, List.getD_eq_getElem _ _ (by wr_omega)]

/-- Embed an index in `swapPop xs idx` back into the original index in `xs`, avoiding `idx`. -/
def swapPopIdx (len idx j : ℕ) : ℕ :=
  if j = idx then len - 1 else j

lemma swapPopIdx_lt {len idx j : ℕ} (hidx : idx < len) (hj : j < len - 1) :
    swapPopIdx len idx j < len := by
  unfold swapPopIdx; split_ifs <;> wr_omega

lemma swapPopIdx_ne {len idx j : ℕ} (hj : j < len - 1) :
    swapPopIdx len idx j ≠ idx := by
  unfold swapPopIdx; split_ifs <;> wr_omega

lemma swapPopIdx_inj {len idx j₁ j₂ : ℕ} (hj₁ : j₁ < len - 1) (hj₂ : j₂ < len - 1)
    (heq : swapPopIdx len idx j₁ = swapPopIdx len idx j₂) : j₁ = j₂ := by
  unfold swapPopIdx at heq
  split_ifs at heq <;> wr_omega

lemma swapPop_getElem_eq_swapPopIdx {α : Type*} [Inhabited α] {xs : List α} {idx j : ℕ}
    (hidx : idx < xs.length) (hj : j < xs.length - 1) :
    (swapPop xs idx)[j]'(by rw [swapPop_length]; wr_omega) =
      xs[swapPopIdx xs.length idx j]'(swapPopIdx_lt hidx hj) := by
  unfold swapPopIdx
  split_ifs with hji
  · subst hji; exact swapPop_getElem_self (by wr_omega)
  · exact swapPop_getElem_of_ne hidx hj hji

lemma mem_of_mem_swapPop {α : Type*} [Inhabited α] {xs : List α} {idx : ℕ}
    (hidx : idx < xs.length) {x : α} (hx : x ∈ swapPop xs idx) : x ∈ xs := by
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  rw [swapPop_length] at hj
  rw [swapPop_getElem_eq_swapPopIdx hidx hj]
  exact List.getElem_mem _

lemma mem_swapPop_of_getElem_ne {α : Type*} [Inhabited α] {xs : List α} {idx a : ℕ}
    (hidx : idx < xs.length) (ha : a < xs.length) (hne : a ≠ idx) :
    xs[a]'ha ∈ swapPop xs idx := by
  by_cases hlast : a + 1 = xs.length
  · have hlt : idx + 1 < xs.length := by wr_omega
    have hget := swapPop_getElem_self (xs := xs) hlt
    have heq : xs.length - 1 = a := by wr_omega
    simp only [heq] at hget
    rw [← hget]
    exact List.getElem_mem _
  · have ha' : a < xs.length - 1 := by wr_omega
    rw [← swapPop_getElem_of_ne hidx ha' hne]
    exact List.getElem_mem _

/-! ## 2. Off-wall simple paths, H-paths, and rays -/

/-- A simple path `L` of length `≥ 2` in `G_off`. -/
def IsOffWallPath (G_off : Graph) (L : List ℕ) : Prop :=
  2 ≤ L.length ∧
  L.Nodup ∧
  (∀ v ∈ L, v < G_off.n) ∧
  (∀ i (hi : i + 1 < L.length), hasEdge G_off (L[i]'(by wr_omega)) (L[i + 1]'hi))

/-- A simple `H`-path `L` in `G_off` whose endpoints lie in `W_V` and internal vertices avoid `W_V`. -/
def IsOffWallHPath (G_off : Graph) (W_V : Set ℕ) (L : List ℕ) : Prop :=
  IsOffWallPath G_off L ∧
  L.headD 0 ∈ W_V ∧
  L.getLastD 0 ∈ W_V ∧
  (∀ i, 0 < i → i + 1 < L.length → L.getD i 0 ∉ W_V)

/-- A simple ray `L` in `G_off` from center `c ∉ W_V` to a leaf in `W_V`, with all vertices before
the last avoiding `W_V`. -/
def IsOffWallRay (G_off : Graph) (W_V : Set ℕ) (c : ℕ) (L : List ℕ) : Prop :=
  IsOffWallPath G_off L ∧
  L.headD 0 = c ∧
  c ∉ W_V ∧
  L.getLastD 0 ∈ W_V ∧
  (∀ i, i + 1 < L.length → L.getD i 0 ∉ W_V)

lemma list_headD_eq_getElem0 {L : List ℕ} (h : 0 < L.length) : L.headD 0 = L[0]'h := by
  cases L with | nil => simp at h | cons _ _ => rfl

lemma list_getLastD_eq_getElem {L : List ℕ} (h : 0 < L.length) :
    L.getLastD 0 = L[L.length - 1]'(by wr_omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by wr_omega)]; rfl

lemma list_headD_reverse {L : List ℕ} (h : 0 < L.length) :
    L.reverse.headD 0 = L.getLastD 0 := by
  rw [list_headD_eq_getElem0 (by simpa using h), List.getElem_reverse,
    list_getLastD_eq_getElem h]
  simp

lemma list_getLastD_reverse {L : List ℕ} (h : 0 < L.length) :
    L.reverse.getLastD 0 = L.headD 0 := by
  rw [list_getLastD_eq_getElem (by simpa using h), List.getElem_reverse,
    list_headD_eq_getElem0 h]
  congr 1; simp

lemma IsOffWallPath.reverse {G_off : Graph} {L : List ℕ} (hL : IsOffWallPath G_off L) :
    IsOffWallPath G_off L.reverse := by
  rcases hL with ⟨hlen, hnd, hlt, hadj⟩
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnd,
    fun v hv => hlt v (List.mem_reverse.mp hv), ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h1 := hadj (L.length - 1 - (i + 1)) (by wr_omega)
  have heq : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by wr_omega
  exact hasEdge_symm (by simpa only [heq] using h1)

lemma IsOffWallPath.take {G_off : Graph} {L : List ℕ} (hL : IsOffWallPath G_off L)
    {k : ℕ} (hk2 : 2 ≤ k) (hkle : k ≤ L.length) :
    IsOffWallPath G_off (L.take k) := by
  rcases hL with ⟨_, hnd, hlt, hadj⟩
  refine ⟨by rw [List.length_take]; wr_omega, hnd.sublist (List.take_sublist k L),
    fun v hv => hlt v (List.mem_of_mem_take hv), ?_⟩
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact hadj i (by wr_omega)

lemma IsOffWallPath.drop {G_off : Graph} {L : List ℕ} (hL : IsOffWallPath G_off L)
    {k : ℕ} (hk : k + 2 ≤ L.length) :
    IsOffWallPath G_off (L.drop k) := by
  rcases hL with ⟨_, hnd, hlt, hadj⟩
  refine ⟨by rw [List.length_drop]; wr_omega, hnd.sublist (List.drop_sublist k L),
    fun v hv => hlt v (List.mem_of_mem_drop hv), ?_⟩
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have heq : k + (i + 1) = (k + i) + 1 := by wr_omega
  simpa only [heq] using hadj (k + i) (by wr_omega)

lemma IsOffWallPath.append_tail {G_off : Graph} {A B : List ℕ}
    (hA : IsOffWallPath G_off A) (hB : IsOffWallPath G_off B)
    (hmeet : A.getLastD 0 = B.headD 0)
    (hdisj : ∀ x, x ∈ A → x ∈ B → x = B.headD 0) :
    IsOffWallPath G_off (A ++ B.tail) := by
  rcases hA with ⟨hAlen, hAnd, hAlt, hAadj⟩
  rcases hB with ⟨hBlen, hBnd, hBlt, hBadj⟩
  cases hBeq : B with
  | nil => simp [hBeq] at hBlen
  | cons b0 bs =>
    subst hBeq
    simp only [List.tail_cons, List.headD_cons] at hmeet hdisj ⊢
    have hb0_not_bs : b0 ∉ bs := (List.nodup_cons.mp hBnd).1
    have hbs_nd : bs.Nodup := (List.nodup_cons.mp hBnd).2
    have hAB_disj : ∀ x ∈ A, ∀ y ∈ bs, x ≠ y := by
      intro x hx y hy heq; subst heq
      exact hb0_not_bs (hdisj x hx (List.mem_cons_of_mem b0 hy) ▸ hy)
    refine ⟨by simp; wr_omega, List.nodup_append.2 ⟨hAnd, hbs_nd, hAB_disj⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hAlt v hv
      · exact hBlt v (List.mem_cons_of_mem b0 hv)
    · intro i hi
      rw [List.length_append] at hi
      by_cases hiA : i + 1 < A.length
      · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left hiA]
        exact hAadj i hiA
      · by_cases hiEq : i + 1 = A.length
        · rw [List.getElem_append_left (by wr_omega), List.getElem_append_right (by wr_omega)]
          have h1 : A[i]'(by wr_omega) = b0 := by
            have := list_getLastD_eq_getElem (by wr_omega : 0 < A.length)
            have heqi : i = A.length - 1 := by wr_omega
            simpa only [heqi, ← this] using hmeet
          have hbs_pos : 1 ≤ bs.length := by simp at hBlen; wr_omega
          have heq0 : i + 1 - A.length = 0 := by wr_omega
          have h2 : bs[i + 1 - A.length]'(by wr_omega) = (b0 :: bs)[1]'(by simp; wr_omega) := by
            simp only [heq0, List.getElem_cons_succ]
          rw [h1, h2]
          exact hBadj 0 (by simp; wr_omega)
        · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]
          have hstep := hBadj (i + 1 - A.length) (by simp at hBlen ⊢; wr_omega)
          have heq1 : (b0 :: bs)[i + 1 - A.length]'(by simp at hBlen ⊢; wr_omega) =
              bs[i - A.length]'(by wr_omega) := by
            have hpos : i + 1 - A.length = (i - A.length) + 1 := by wr_omega
            simp only [hpos, List.getElem_cons_succ]
          have heq2 : (b0 :: bs)[i + 1 - A.length + 1]'(by simp at hBlen ⊢; wr_omega) =
              bs[i + 1 - A.length]'(by wr_omega) := by
            simp only [List.getElem_cons_succ]
          rw [← heq1, ← heq2]
          exact hstep

lemma IsOffWallPath.append_tail_headD {A B : List ℕ} (hA : 0 < A.length) :
    (A ++ B.tail).headD 0 = A.headD 0 := by
  cases A with | nil => simp at hA | cons _ _ => rfl

lemma IsOffWallPath.append_tail_getLastD {A B : List ℕ} (hB : 2 ≤ B.length) :
    (A ++ B.tail).getLastD 0 = B.getLastD 0 := by
  cases B with
  | nil => simp at hB
  | cons b0 bs =>
    cases bs with
    | nil => simp at hB
    | cons b1 bs' =>
      have hne : (b1 :: bs') ≠ [] := List.cons_ne_nil _ _
      simp only [List.tail_cons, List.getLastD_eq_getLast?,
        List.getLast?_eq_getLast_of_ne_nil (List.append_ne_nil_of_right_ne_nil A hne),
        List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil b0 (b1 :: bs')),
        List.getLast_append_of_ne_nil _ hne, List.getLast_cons hne]

/-- Lift ANY simple path `L` in `offWallGraph G we mz` to a `GraphMinor` path subgraph `P ≤ G'`
that is edge-disjoint from `H_drawn.graph` and whose vertices are `{v | v ∈ L}`, all `∉ Z`. -/
theorem offWallPath_to_gmGraph {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    {L : List ℕ} (hL : IsOffWallPath (offWallGraph G we mz) L) :
    let G' := GM09.subgraphUnion (G.toGMGraph hG)
      ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
    ∃ P : _root_.Graph ℕ ℕ,
      IsGraphPathWithEnds G' P (L.headD 0) (L.getLastD 0) ∧
      V(P) = {v | v ∈ L} ∧
      Disjoint E(P) E(H_drawn.graph) ∧
      (∀ v ∈ L, v < G.n ∧ v ∉ Z) := by
  intro G'
  rcases hL with ⟨hlen, hnd, _, hadj⟩
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hstepG : ∀ k : Fin (L.length - 1),
      ∃ j : Fin G.m, Joins (G.edge j) (L[k.1]'(by wr_omega)) (L[k.1 + 1]'(by wr_omega)) ∧
        j.1 ∉ E(H_drawn.graph) ∧ (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
    intro k
    obtain ⟨e', hjoin⟩ := (hasEdge_iff_exists_fin _ _ _).mp (hadj k.1 (by wr_omega))
    obtain ⟨j, heq, hnotW, h1, h2⟩ := offWallGraph_edge_spec hWE hZ hG (j' := e')
    exact ⟨j, heq ▸ hjoin, hnotW, h1, h2⟩
  have hV_spec : ∀ v ∈ L, v < G.n ∧ v ∉ Z := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hk1 : k + 1 < L.length
    · obtain ⟨j, hjoin, _, h1, h2⟩ := hstepG ⟨k, by wr_omega⟩
      have hgv := hG _ (List.getElem_mem j.2)
      rcases hjoin with ⟨ha, _⟩ | ⟨_, hb⟩
      · rw [← ha]; exact ⟨hgv.1, h1⟩
      · rw [← hb]; exact ⟨hgv.2, h2⟩
    · obtain ⟨j, hjoin, _, h1, h2⟩ := hstepG ⟨k - 1, by wr_omega⟩
      have hgv := hG _ (List.getElem_mem j.2)
      have hsub : k - 1 + 1 = k := by wr_omega
      simp only [hsub] at hjoin
      rcases hjoin with ⟨_, hb⟩ | ⟨ha, _⟩
      · rw [← hb]; exact ⟨hgv.2, h2⟩
      · rw [← ha]; exact ⟨hgv.1, h1⟩
  let P_md : Path := ⟨L, List.ofFn fun k : Fin (L.length - 1) => (hstepG k).choose.1⟩
  have hP_md : P_md.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hne, hnd, by simp [P_md]; wr_omega, fun v hv => (hV_spec v hv).1, ?_⟩
    intro ⟨k, hk⟩
    have hk' : k < L.length - 1 := by simpa [P_md] using hk
    have hsp := (hstepG ⟨k, hk'⟩).choose_spec
    have hlt := (hstepG ⟨k, hk'⟩).choose.2
    have hget : P_md.edges[k]'hk = (hstepG ⟨k, hk'⟩).choose.1 := by simp [P_md, List.getElem_ofFn]
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hed : G.edge ⟨P_md.edges[k]'hk, hget ▸ hlt⟩ = G.edge (hstepG ⟨k, hk'⟩).choose := by
      congr 1; exact Fin.ext hget
    change Joins (G.edge ⟨P_md.edges[k]'hk, hget ▸ hlt⟩) (L.getD k 0) (L.getD (k + 1) 0)
    rw [hed, List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    exact hsp.1
  let P_gm := P_md.toGMSubgraph G hG hP_md
  have hPgm_G := Path.toGMSubgraph_isGraphPathWithEnds hG hP_md
  have hPgm_V : V(P_gm) = {v | v ∈ L} := Path.vertexSet_toGMSubgraph hG hP_md
  have hPgm_E : E(P_gm) = {e | e ∈ P_md.edges} := Path.edgeSet_toGMSubgraph hG hP_md
  have hPgm_le_G' : P_gm ≤ G' := by
    refine ⟨fun v hv => ?_, fun e x y hlink => ?_⟩
    · have hvG := hPgm_G.1.vertexSet_mono hv
      rw [hPgm_V] at hv
      exact (GM09.le_subgraphUnion_left hle_ind hHG).vertexSet_mono ⟨hvG, (hV_spec v hv).2⟩
    · have hlink_G : (G.toGMGraph hG).IsLink e x y := hlink.mono hPgm_G.1
      have he_mem : e ∈ P_md.edges := by have := hlink.edge_mem; rwa [hPgm_E] at this
      rcases List.mem_ofFn.mp he_mem with ⟨k, rfl⟩
      have hsp := (hstepG k).choose_spec
      have hnotZ_xy : x ∉ Z ∧ y ∉ Z := by
        rcases hlink_G with ⟨hm, hj⟩
        have hed : G.edge ⟨(hstepG k).choose.1, hm⟩ = G.edge (hstepG k).choose := rfl
        rw [hed] at hj
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hsp.2.2.1, hsp.2.2.2⟩
        · exact ⟨hsp.2.2.2, hsp.2.2.1⟩
      have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)).IsLink ((hstepG k).choose.1) x y := by
        rw [_root_.Graph.induce_isLink]
        exact ⟨hlink_G, ⟨hlink_G.left_mem, hnotZ_xy.1⟩, ⟨hlink_G.right_mem, hnotZ_xy.2⟩⟩
      exact hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hHG)
  have hEdisj : Disjoint E(P_gm) E(H_drawn.graph) := by
    rw [hPgm_E, Set.disjoint_left]
    intro e he
    rcases List.mem_ofFn.mp he with ⟨k, rfl⟩
    exact (hstepG k).choose_spec.2.1
  exact ⟨P_gm, ⟨hPgm_le_G', hPgm_G.2⟩, hPgm_V, hEdisj, hV_spec⟩

/-! ## 3. Concrete `RawSpider` -/

/-- A concrete spider stored as explicit vertex lists: either a 2-leaf `H`-path `two path`,
or a `≥ 3`-leaf spider `many center rays` where every ray runs from `center` to a leaf. -/
inductive RawSpider where
  | two (path : List ℕ)
  | many (center : ℕ) (rays : List (List ℕ))
  deriving Inhabited

namespace RawSpider

def leaves : RawSpider → List ℕ
  | two L => [L.headD 0, L.getLastD 0]
  | many _ rs => rs.map (fun R => R.getLastD 0)

def center : RawSpider → ℕ
  | two _ => 0
  | many c _ => c

def verts : RawSpider → Set ℕ
  | two L => {v | v ∈ L}
  | many _ rs => {v | ∃ R ∈ rs, v ∈ R}

def offWallVerts (W_V : Set ℕ) (S : RawSpider) : Set ℕ := S.verts \ W_V

def Valid (G_off : Graph) (W_V : Set ℕ) : RawSpider → Prop
  | two L => IsOffWallHPath G_off W_V L
  | many c rs =>
      3 ≤ rs.length ∧
      (∀ R ∈ rs, IsOffWallRay G_off W_V c R) ∧
      (∀ i j (hi : i < rs.length) (hj : j < rs.length), i ≠ j →
        ∀ v, v ∈ rs[i] → v ∈ rs[j] → v = c)

/-- Whether a `RawSpider` covers subwall `H_i`. -/
def Covers (S : RawSpider) (H_i : GM13.Wall ℕ ℕ) : Prop :=
  ∃ v ∈ S.leaves, ∃ u ∈ S.leaves, v ∈ H_i.insideVerts ∧ u ∉ V(H_i.graph)

lemma Valid.leaves_nodup {G_off : Graph} {W_V : Set ℕ} {S : RawSpider} (hS : S.Valid G_off W_V) :
    S.leaves.Nodup := by
  cases S with
  | two L =>
    rcases hS with ⟨⟨hlen, hnd, _, _⟩, _, _, _⟩
    simp only [leaves, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro heq
    rw [list_headD_eq_getElem0 (by wr_omega), list_getLastD_eq_getElem (by wr_omega)] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    wr_omega
  | many c rs =>
    rcases hS with ⟨_, hray, hdisj⟩
    simp only [leaves]
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at hij
    apply Fin.ext
    by_contra hne
    have hri := hray (rs[i]'hi) (List.getElem_mem hi)
    have hrj := hray (rs[j]'hj) (List.getElem_mem hj)
    have hmi : (rs[i]'hi).getLastD 0 ∈ rs[i]'hi := by
      rw [list_getLastD_eq_getElem (by have := hri.1.1; wr_omega)]; exact List.getElem_mem _
    have hmj : (rs[i]'hi).getLastD 0 ∈ rs[j]'hj := by
      rw [hij, list_getLastD_eq_getElem (by have := hrj.1.1; wr_omega)]; exact List.getElem_mem _
    have heqc := hdisj i j hi hj hne _ hmi hmj
    exact hri.2.2.1 (heqc ▸ hri.2.2.2.1)

lemma Valid.leaves_length_ge_two {G_off : Graph} {W_V : Set ℕ} {S : RawSpider}
    (hS : S.Valid G_off W_V) : 2 ≤ S.leaves.length := by
  cases S with
  | two L => simp [leaves]
  | many c rs => simp only [leaves, List.length_map]; have := hS.1; wr_omega

lemma Valid.leaves_eq_inter_wall {G_off : Graph} {W_V : Set ℕ} {S : RawSpider}
    (hS : S.Valid G_off W_V) : {v | v ∈ S.leaves} = S.verts ∩ W_V := by
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff]
  cases S with
  | two L =>
    rcases hS with ⟨⟨hlen, _, _, _⟩, hhead, hlast, hint⟩
    simp only [leaves, verts, List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨by rw [list_headD_eq_getElem0 (by wr_omega)]; exact List.getElem_mem _, hhead⟩
      · exact ⟨by rw [list_getLastD_eq_getElem (by wr_omega)]; exact List.getElem_mem _, hlast⟩
    · rintro ⟨hvL, hvW⟩
      rcases List.mem_iff_getElem.mp hvL with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · left; subst hi0; rw [list_headD_eq_getElem0 (by wr_omega)]
      · by_cases hil : i + 1 = L.length
        · right; rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        · exfalso
          have hni := hint i (by wr_omega) (by wr_omega)
          rw [List.getD_eq_getElem _ _ hi] at hni
          exact hni hvW
  | many c rs =>
    rcases hS with ⟨_, hray, _⟩
    simp only [leaves, verts, List.mem_map, mem_ofPred_eq]
    constructor
    · rintro ⟨R, hR, rfl⟩
      have hr := hray R hR
      exact ⟨⟨R, hR, by rw [list_getLastD_eq_getElem (by have := hr.1.1; wr_omega)]; exact List.getElem_mem _⟩,
        hr.2.2.2.1⟩
    · rintro ⟨⟨R, hR, hvR⟩, hvW⟩
      have hr := hray R hR
      rcases List.mem_iff_getElem.mp hvR with ⟨i, hi, rfl⟩
      by_cases hil : i + 1 = R.length
      · refine ⟨R, hR, ?_⟩
        rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
      · exfalso
        have hni := hr.2.2.2.2 i (by wr_omega)
        rw [List.getD_eq_getElem _ _ hi] at hni
        exact hni hvW

/-- Drop ray `r` from a valid `many c rs` spider via `swapPop`, demoting to `two` if 2 rays remain. -/
def dropRay (c r : ℕ) (rs : List (List ℕ)) : RawSpider :=
  let rs' := swapPop rs r
  if rs'.length = 2 then
    RawSpider.two ((rs'.getD 0 []).reverse ++ (rs'.getD 1 []).tail)
  else
    RawSpider.many c rs'

lemma dropRay_spec {G_off : Graph} {W_V : Set ℕ} {c r : ℕ} {rs : List (List ℕ)}
    (hS : (RawSpider.many c rs).Valid G_off W_V) (hr : r < rs.length) :
    let S' := dropRay c r rs
    let rs' := swapPop rs r
    S'.Valid G_off W_V ∧
    S'.leaves = rs'.map (fun Q => Q.getLastD 0) ∧
    S'.verts = {v | ∃ Q ∈ rs', v ∈ Q} ∧
    (∀ a (ha : a < rs'.length), ∀ v, v ∈ rs'[a]'ha → v ∈ rs[r]'hr → v = c) ∧
    S'.offWallVerts W_V ⊆ (RawSpider.many c rs).offWallVerts W_V := by
  rcases hS with ⟨h3, hrays, hray_disj⟩
  wr_set rs' := swapPop rs r
  have hrs'_len : rs'.length = rs.length - 1 := swapPop_length rs r
  have hrs'_mem : ∀ Q ∈ rs', Q ∈ rs := fun Q hQ => mem_of_mem_swapPop hr hQ
  have hrs'_disj : ∀ a b (ha : a < rs'.length) (hb : b < rs'.length), a ≠ b →
      ∀ v, v ∈ rs'[a]'ha → v ∈ rs'[b]'hb → v = c := by
    intro a b ha hb hab v hva hvb
    rw [swapPop_getElem_eq_swapPopIdx hr (by wr_omega)] at hva hvb
    exact hray_disj _ _ (swapPopIdx_lt hr (by wr_omega)) (swapPopIdx_lt hr (by wr_omega))
      (fun h => hab (swapPopIdx_inj (by wr_omega) (by wr_omega) h)) v hva hvb
  have hrs'_disj_R : ∀ a (ha : a < rs'.length), ∀ v, v ∈ rs'[a]'ha → v ∈ rs[r]'hr → v = c := by
    intro a ha v hva hvR
    rw [swapPop_getElem_eq_swapPopIdx hr (by wr_omega)] at hva
    exact hray_disj _ r (swapPopIdx_lt hr (by wr_omega)) hr (swapPopIdx_ne (by wr_omega)) v hva hvR
  have hmain : (dropRay c r rs).Valid G_off W_V ∧
      (dropRay c r rs).leaves = rs'.map (fun Q => Q.getLastD 0) ∧
      (dropRay c r rs).verts = {v | ∃ Q ∈ rs', v ∈ Q} := by
    dsimp only [dropRay]
    change (if rs'.length = 2 then RawSpider.two ((rs'.getD 0 []).reverse ++ (rs'.getD 1 []).tail)
        else RawSpider.many c rs').Valid G_off W_V ∧
      (if rs'.length = 2 then RawSpider.two ((rs'.getD 0 []).reverse ++ (rs'.getD 1 []).tail)
        else RawSpider.many c rs').leaves = rs'.map (fun Q => Q.getLastD 0) ∧
      (if rs'.length = 2 then RawSpider.two ((rs'.getD 0 []).reverse ++ (rs'.getD 1 []).tail)
        else RawSpider.many c rs').verts = {v | ∃ Q ∈ rs', v ∈ Q}
    by_cases h2 : rs'.length = 2
    · simp only [h2, ↓reduceIte]
      wr_set A := rs'[0]'(by wr_omega)
      wr_set B := rs'[1]'(by wr_omega)
      have hA_eq : rs'.getD 0 [] = A := List.getD_eq_getElem _ _ (by wr_omega)
      have hB_eq : rs'.getD 1 [] = B := List.getD_eq_getElem _ _ (by wr_omega)
      rw [hA_eq, hB_eq]
      have hA_ray := hrays A (hrs'_mem A (List.getElem_mem (by wr_omega)))
      have hB_ray := hrays B (hrs'_mem B (List.getElem_mem (by wr_omega)))
      have hAB_disj : ∀ x, x ∈ A.reverse → x ∈ B → x = B.headD 0 := by
        intro x hxA hxB
        rw [hB_ray.2.1]
        exact hrs'_disj 0 1 (by wr_omega) (by wr_omega) (by wr_omega) x (List.mem_reverse.mp hxA) hxB
      have hP : IsOffWallPath G_off (A.reverse ++ B.tail) :=
        IsOffWallPath.append_tail hA_ray.1.reverse hB_ray.1
          (by rw [list_getLastD_reverse (by have := hA_ray.1.1; wr_omega), hA_ray.2.1, hB_ray.2.1])
          hAB_disj
      refine ⟨⟨hP, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [IsOffWallPath.append_tail_headD (by simp; have := hA_ray.1.1; wr_omega),
          list_headD_reverse (by have := hA_ray.1.1; wr_omega)]
        exact hA_ray.2.2.2.1
      · rw [IsOffWallPath.append_tail_getLastD hB_ray.1.1]
        exact hB_ray.2.2.2.1
      · intro i hi0 hi1 hvW
        rw [List.getD_eq_getElem _ _ (by wr_omega)] at hvW
        by_cases hiA : i < A.reverse.length
        · rw [List.getElem_append_left hiA, List.getElem_reverse] at hvW
          rw [List.length_reverse] at hiA
          have hni := hA_ray.2.2.2.2 (A.length - 1 - i) (by wr_omega)
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at hni
          exact hni hvW
        · have hiA' : A.length ≤ i := by simpa [List.length_reverse] using hiA
          rw [List.getElem_append_right (by wr_omega)] at hvW
          cases hBeq : B with
          | nil => have := hB_ray.1.1; simp [hBeq] at this
          | cons b0 bt =>
            simp only [hBeq, List.tail_cons, List.length_append, List.length_reverse] at hvW hi1
            have hni := hB_ray.2.2.2.2 (i - A.length + 1) (by
              simp only [hBeq, List.length_cons] at hi1 ⊢; wr_omega)
            rw [List.getD_eq_getElem _ _ (by simp only [hBeq, List.length_cons] at hi1 ⊢; wr_omega)] at hni
            simp only [hBeq, List.getElem_cons_succ] at hni
            exact hni hvW
      · cases hrs'eq : rs' with
        | nil => simp [hrs'eq] at h2
        | cons q0 qs0 =>
          cases qs0 with
          | nil => simp [hrs'eq] at h2
          | cons q1 qs1 =>
            cases qs1 with
            | cons _ _ => simp [hrs'eq] at h2
            | nil =>
              have hA0 : A = q0 := by simp [A, hrs'eq]
              have hB1 : B = q1 := by simp [B, hrs'eq]
              simp only [RawSpider.leaves, List.map_cons, List.map_nil]
              rw [IsOffWallPath.append_tail_headD (by simp; have := hA_ray.1.1; wr_omega),
                list_headD_reverse (by have := hA_ray.1.1; wr_omega),
                IsOffWallPath.append_tail_getLastD hB_ray.1.1, hA0, hB1]
      · ext v; simp only [RawSpider.verts, mem_ofPred_eq, List.mem_append, List.mem_reverse]
        constructor
        · rintro (hvA | hvB)
          · exact ⟨A, List.getElem_mem (by wr_omega), hvA⟩
          · exact ⟨B, List.getElem_mem (by wr_omega), List.mem_of_mem_tail hvB⟩
        · rintro ⟨Q, hQ, hvQ⟩
          rcases List.mem_iff_getElem.mp hQ with ⟨a, ha, rfl⟩
          have ha01 : a = 0 ∨ a = 1 := by wr_omega
          rcases ha01 with rfl | rfl
          · exact Or.inl hvQ
          · cases hBeq : B with
            | nil => have := hB_ray.1.1; simp [hBeq] at this
            | cons b0 bt =>
              change v ∈ B at hvQ
              rw [hBeq] at hvQ
              rcases List.mem_cons.mp hvQ with rfl | hvt
              · left
                have hb0c : v = c := by have := hB_ray.2.1; rw [hBeq] at this; exact this
                rw [hb0c, ← hA_ray.2.1, list_headD_eq_getElem0 (by have := hA_ray.1.1; wr_omega)]
                exact List.getElem_mem _
              · exact Or.inr (by simp [hvt])
    · simp only [h2, ↓reduceIte]
      exact ⟨⟨by wr_omega, fun Q hQ => hrays Q (hrs'_mem Q hQ), hrs'_disj⟩, rfl, rfl⟩
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, hrs'_disj_R, ?_⟩
  intro v ⟨hv, hvW⟩
  rw [hmain.2.2] at hv
  rcases hv with ⟨Q, hQ, hvQ⟩
  exact ⟨⟨Q, hrs'_mem Q hQ, hvQ⟩, hvW⟩

/-- Lift a valid `RawSpider` in `offWallGraph G we mz` to a `GM13.SpiderTree G' H_drawn`. -/
theorem Valid.toSpiderTree {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    {S : RawSpider} (hS : S.Valid (offWallGraph G we mz) V(H_drawn.graph)) :
    let G' := GM09.subgraphUnion (G.toGMGraph hG)
      ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
    ∃ T : GM13.SpiderTree G' H_drawn,
      T.leaves = S.leaves.toFinset ∧
      V(T.tree) = S.verts ∧
      (∀ v ∈ V(T.tree), v < G.n ∧ v ∉ Z) ∧
      (3 ≤ S.leaves.length →
        ∃ ray : ℕ → _root_.Graph ℕ ℕ,
          S.center ∈ V(T.tree) \ V(H_drawn.graph) ∧
          (∀ u ∈ T.leaves, IsGraphPathWithEnds G' (ray u) S.center u ∧
            V(ray u) ∩ V(H_drawn.graph) = {u} ∧ Disjoint E(ray u) E(H_drawn.graph)) ∧
          (∀ u₁ ∈ T.leaves, ∀ u₂ ∈ T.leaves, u₁ ≠ u₂ → V(ray u₁) ∩ V(ray u₂) = {S.center})) := by
  intro G'
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  cases S with
  | two L =>
    rcases hS with ⟨hP, hhead, hlast, hint⟩
    obtain ⟨P, hP_path, hPV, hPE, hVZ⟩ := offWallPath_to_gmGraph hG hHG hWE hZ hP
    have hfl_ne : L.headD 0 ≠ L.getLastD 0 := by
      rw [list_headD_eq_getElem0 (by have := hP.1; wr_omega),
        list_getLastD_eq_getElem (by have := hP.1; wr_omega)]
      intro heq
      have := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
      have := hP.1; wr_omega
    have hP_inter : V(P) ∩ V(H_drawn.graph) = {L.headD 0, L.getLastD 0} := by
      have h1 := Valid.leaves_eq_inter_wall (S := two L) ⟨hP, hhead, hlast, hint⟩
      rw [hPV]
      change (two L).verts ∩ V(H_drawn.graph) = _
      rw [← h1]
      ext v; simp [leaves]
    have hHP : IsHPathWithEnds G' H_drawn.graph P (L.headD 0) (L.getLastD 0) :=
      ⟨hHG', hP_path, hfl_ne, hhead, hlast, hP_inter, hPE⟩
    let T := SpiderTree.ofHPath hHP
    refine ⟨T, ?_, hPV, fun v hv => hVZ v (by rw [SpiderTree.ofHPath_tree, hPV] at hv; exact hv),
      fun h3 => by simp [leaves] at h3⟩
    ext v; simp [T, leaves]
  | many c rs =>
    rcases hS with ⟨h3, hrays, hdisj⟩
    have hnd_leaves := Valid.leaves_nodup (S := many c rs) ⟨h3, hrays, hdisj⟩
    have hc_notW : c ∉ V(H_drawn.graph) :=
      (hrays (rs[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))).2.2.1
    have hlift : ∀ R : List ℕ, R ∈ rs →
        ∃ P : _root_.Graph ℕ ℕ,
          IsGraphPathWithEnds G' P c (R.getLastD 0) ∧
          V(P) = {v | v ∈ R} ∧
          V(P) ∩ V(H_drawn.graph) = {R.getLastD 0} ∧
          Disjoint E(P) E(H_drawn.graph) ∧
          (∀ v ∈ R, v < G.n ∧ v ∉ Z) := by
      intro R hR
      have hr := hrays R hR
      obtain ⟨P, hP_path, hPV, hPE, hVZ⟩ := offWallPath_to_gmGraph hG hHG hWE hZ hr.1
      rw [hr.2.1] at hP_path
      refine ⟨P, hP_path, hPV, ?_, hPE, hVZ⟩
      ext v; rw [hPV]; simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hvR, hvW⟩
        rcases List.mem_iff_getElem.mp hvR with ⟨i, hi, rfl⟩
        by_cases hil : i + 1 = R.length
        · rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        · exfalso
          have hni := hr.2.2.2.2 i (by wr_omega)
          rw [List.getD_eq_getElem _ _ hi] at hni
          exact hni hvW
      · rintro rfl
        exact ⟨by rw [list_getLastD_eq_getElem (by have := hr.1.1; wr_omega)]; exact List.getElem_mem _,
          hr.2.2.2.1⟩
    let Lfin : Finset ℕ := (many c rs).leaves.toFinset
    have hLcard : 3 ≤ Lfin.card := by
      dsimp [Lfin, leaves]
      rw [List.toFinset_card_of_nodup (by simpa [leaves] using hnd_leaves), List.length_map]
      exact h3
    have hfindR : ∀ u : ℕ, u ∈ Lfin → ∃ R ∈ rs, R.getLastD 0 = u := by
      intro u hu; simpa [Lfin, leaves] using hu
    let rayOf : ℕ → _root_.Graph ℕ ℕ := fun u =>
      if hu : u ∈ Lfin then (hlift _ (hfindR u hu).choose_spec.1).choose else ⊥
    have hrayOf_spec : ∀ u (hu : u ∈ Lfin),
        let R := (hfindR u hu).choose
        R ∈ rs ∧ R.getLastD 0 = u ∧
        IsGraphPathWithEnds G' (rayOf u) c u ∧
        V(rayOf u) = {v | v ∈ R} ∧
        V(rayOf u) ∩ V(H_drawn.graph) = {u} ∧
        Disjoint E(rayOf u) E(H_drawn.graph) ∧
        (∀ v ∈ R, v < G.n ∧ v ∉ Z) := by
      intro u hu
      rcases (hfindR u hu).choose_spec with ⟨hR1, hR2⟩
      wr_set P0 := (hlift _ hR1).choose
      have hsp := (hlift _ hR1).choose_spec
      have hray_eq : rayOf u = P0 := by simp only [rayOf, hu, ↓reduceDIte]; rfl
      refine ⟨hR1, hR2, ?_, ?_, ?_, ?_, hsp.2.2.2.2⟩
      · rw [hray_eq, ← hR2]; exact hsp.1
      · rw [hray_eq]; exact hsp.2.1
      · rw [hray_eq, ← hR2]; exact hsp.2.2.1
      · rw [hray_eq]; exact hsp.2.2.2.1
    have hray_disj : ∀ u₁ ∈ Lfin, ∀ u₂ ∈ Lfin, u₁ ≠ u₂ →
        V(rayOf u₁) ∩ V(rayOf u₂) = {c} := by
      intro u₁ hu₁ u₂ hu₂ hne
      obtain ⟨hR1, hL1, hP1, hV1, _, _, _⟩ := hrayOf_spec u₁ hu₁
      obtain ⟨hR2, hL2, hP2, hV2, _, _, _⟩ := hrayOf_spec u₂ hu₂
      rcases List.mem_iff_getElem.mp hR1 with ⟨i1, hi1, hEq1⟩
      rcases List.mem_iff_getElem.mp hR2 with ⟨i2, hi2, hEq2⟩
      have hi12 : i1 ≠ i2 := by
        intro heq; subst heq
        exact hne (hL1.symm.trans ((congrArg (fun R => R.getLastD 0) (hEq1.symm.trans hEq2)).trans hL2))
      ext v; simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hv1, hv2⟩
        rw [hV1] at hv1; rw [hV2] at hv2
        exact hdisj i1 i2 hi1 hi2 hi12 v (hEq1 ▸ hv1) (hEq2 ▸ hv2)
      · rintro rfl
        exact ⟨hP1.left_mem, hP2.left_mem⟩
    obtain ⟨T, hTL, hTV⟩ := SpiderTree.exists_ofRays hHG' Lfin hLcard c hc_notW rayOf
      (fun u hu => let h := hrayOf_spec u hu; ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      hray_disj
    have hTV_eq : V(T.tree) = (many c rs).verts := by
      rw [hTV]
      ext v; simp only [mem_iUnion, Finset.mem_coe, verts, mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, hv⟩
        obtain ⟨hR, _, _, hV, _, _, _⟩ := hrayOf_spec u hu
        rw [hV] at hv
        exact ⟨_, hR, hv⟩
      · rintro ⟨R, hR, hvR⟩
        have hu : R.getLastD 0 ∈ Lfin := by
          simp only [Lfin, leaves, List.mem_toFinset, List.mem_map]; exact ⟨R, hR, rfl⟩
        obtain ⟨hR', hL', _, hV', _, _, _⟩ := hrayOf_spec (R.getLastD 0) hu
        have hReq : R = (hfindR (R.getLastD 0) hu).choose := by
          rcases List.mem_iff_getElem.mp hR with ⟨i1, hi1, h1⟩
          rcases List.mem_iff_getElem.mp hR' with ⟨i2, hi2, h2⟩
          by_cases heq : i1 = i2
          · subst heq; exact h1.symm.trans h2
          · exfalso
            have hr1 := hrays R hR
            have hm1 : R.getLastD 0 ∈ rs[i1]'hi1 := by
              rw [h1, list_getLastD_eq_getElem (by have := hr1.1.1; wr_omega)]; exact List.getElem_mem _
            have hm2 : R.getLastD 0 ∈ rs[i2]'hi2 := by
              have hr2 := hrays _ hR'
              have hlen2 : 0 < (hfindR (R.getLastD 0) hu).choose.length := by have := hr2.1.1; wr_omega
              rw [← hL', h2, list_getLastD_eq_getElem hlen2]
              exact List.getElem_mem _
            exact hr1.2.2.1 ((hdisj i1 i2 hi1 hi2 heq _ hm1 hm2) ▸ hr1.2.2.2.1)
        refine ⟨R.getLastD 0, hu, ?_⟩
        rw [hV', ← hReq]; exact hvR
    have hVZ_all : ∀ v ∈ V(T.tree), v < G.n ∧ v ∉ Z := by
      intro v hv
      rw [hTV] at hv
      rcases mem_iUnion₂.mp hv with ⟨u, hu, hvu⟩
      obtain ⟨_, _, _, hV, _, _, hVZ⟩ := hrayOf_spec u hu
      rw [hV] at hvu
      exact hVZ v hvu
    have hc_mem_T : c ∈ V(T.tree) := by
      rw [hTV_eq]; refine ⟨rs[0]'(by wr_omega), List.getElem_mem (by wr_omega), ?_⟩
      have hr0 := hrays (rs[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))
      rw [← hr0.2.1, list_headD_eq_getElem0 (by have := hr0.1.1; wr_omega)]; exact List.getElem_mem _
    refine ⟨T, hTL, hTV_eq, hVZ_all, fun _ => ⟨rayOf, ⟨hc_mem_T, hc_notW⟩, ?_, ?_⟩⟩
    · intro u hu
      have h := hrayOf_spec u (hTL ▸ hu)
      exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      exact hray_disj u₁ (hTL ▸ hu₁) u₂ (hTL ▸ hu₂) hne

end RawSpider

/-! ## 4. `RawForestValid`, `RawForestLocalMin`, and pruning/extension steps -/

/-- All off-wall vertices belonging to a `RawForest`. -/
def rawForestOffWall (W_V : Set ℕ) (F : List RawSpider) : Set ℕ :=
  {v | ∃ S ∈ F, v ∈ S.offWallVerts W_V}

/-- Concrete invariant of a `RawForest` covering the first `m` non-dividing subwalls. -/
structure RawForestValid (G_off : Graph) (W_V : Set ℕ) {k : ℕ}
    (H_sub : Fin k → GM13.Wall ℕ ℕ) (m : ℕ) (F : List RawSpider) : Prop where
  spiders_valid : ∀ S ∈ F, S.Valid G_off W_V
  pairwise_disj : ∀ i j (hi : i < F.length) (hj : j < F.length), i ≠ j →
    Disjoint (F[i].offWallVerts W_V) (F[j].offWallVerts W_V)
  covers : ∀ i : Fin k, i.1 < m → ∃ (j : ℕ) (hj : j < F.length), (F[j]'hj).Covers (H_sub i)

/-- Concrete local minimality of a `RawForest` at step `m` (matching `IsLocallyMinimal` on its
lifted `PartialSpiderForest` verbatim). -/
def RawForestLocalMin {k : ℕ} (H_sub : Fin k → GM13.Wall ℕ ℕ) (m : ℕ) (F : List RawSpider) : Prop :=
  (∀ j₀ (_hj₀ : j₀ < F.length), ¬ ∀ i : Fin k, i.1 < m →
    ∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ j₀ ∧ (F[j']'hj').Covers (H_sub i)) ∧
  (∀ j₀ (hj₀ : j₀ < F.length) (w₀ : ℕ), 3 ≤ (F[j₀]'hj₀).leaves.length → w₀ ∈ (F[j₀]'hj₀).leaves →
    ¬ ∀ i : Fin k, i.1 < m →
      (∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ j₀ ∧ (F[j']'hj').Covers (H_sub i)) ∨
      (∃ v ∈ (F[j₀]'hj₀).leaves, ∃ u ∈ (F[j₀]'hj₀).leaves,
        v ≠ w₀ ∧ u ≠ w₀ ∧ v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph)))

/-- Every spider in a locally minimal `RawForest` uniquely covers some subwall `i < m`. -/
lemma RawForestLocalMin.spider_covers_some {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ} {F : List RawSpider}
    (hF : RawForestValid G_off W_V H_sub m F) (hloc : RawForestLocalMin H_sub m F)
    {j₀ : ℕ} (hj₀ : j₀ < F.length) :
    ∃ i : Fin k, i.1 < m ∧ (F[j₀]'hj₀).Covers (H_sub i) ∧
      ∀ j' (hj' : j' < F.length), j' ≠ j₀ → ¬ (F[j']'hj').Covers (H_sub i) := by
  by_contra hnone
  refine hloc.1 j₀ hj₀ (fun i hi => ?_)
  by_cases hcov : (F[j₀]'hj₀).Covers (H_sub i)
  · by_contra hno
    exact hnone ⟨i, hi, hcov, fun j' hj' hne hcov' => hno ⟨j', hj', hne, hcov'⟩⟩
  · obtain ⟨j, hj, hjcov⟩ := hF.covers i hi
    have hjne : j ≠ j₀ := fun h => hcov (by subst h; exact hjcov)
    exact ⟨j, hj, hjne, hjcov⟩

/-- Every spider in a locally minimal `RawForest` has a leaf outside `V(H_i)` for every `i : Fin k`. -/
lemma RawForestLocalMin.spider_has_leaf_outside {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F) {j : ℕ} (hj : j < F.length) (i : Fin k) :
    ∃ u ∈ (F[j]'hj).leaves, u ∉ V((H_sub i).graph) := by
  obtain ⟨i', _, ⟨v', hv', u', hu', hvin', huout'⟩, _⟩ := hloc.spider_covers_some hF hj
  by_cases hii' : i = i'
  · subst hii'; exact ⟨u', hu', huout'⟩
  · exact ⟨v', hv', Set.disjoint_left.mp (hdisj (Ne.symm hii')) ((H_sub i').insideVerts_subset hvin')⟩

/-- If `H_i` is uncovered by a locally minimal `RawForest F`, no spider of `F` hits `(H_i).insideVerts`. -/
lemma RawForestLocalMin.no_inside_vert_of_uncovered {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F) {i : Fin k}
    (huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub i)) :
    ∀ j (hj : j < F.length), ∀ x ∈ (F[j]'hj).verts, x ∉ (H_sub i).insideVerts := by
  intro j hj x hxV hxIn
  have hxW : x ∈ W_V := hsubV i ((H_sub i).insideVerts_subset hxIn)
  have hxLeaf : x ∈ (F[j]'hj).leaves := by
    have h := (hF.spiders_valid _ (List.getElem_mem hj)).leaves_eq_inter_wall
    have : x ∈ {v | v ∈ (F[j]'hj).leaves} := h.symm ▸ ⟨hxV, hxW⟩
    exact this
  obtain ⟨u, huLeaf, huOut⟩ := hloc.spider_has_leaf_outside hdisj hF hj i
  exact huncov j hj ⟨x, hxLeaf, u, huLeaf, hxIn, huOut⟩

/-- In a locally minimal `RawForest`, every leaf `w₀` of a `≥ 3`-leaf spider `F[j₀]` lies in
`(H_sub i₀).insideVerts` for some `i₀ < m`, and every other leaf `w ≠ w₀` of `F[j₀]` lies outside
`V(H_sub i₀)`. -/
lemma RawForestLocalMin.leaf_unique_subwall_of_three {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F) {j₀ : ℕ} (hj₀ : j₀ < F.length)
    (h3 : 3 ≤ (F[j₀]'hj₀).leaves.length) {w₀ : ℕ} (hw₀ : w₀ ∈ (F[j₀]'hj₀).leaves) :
    ∃ i₀ : Fin k, i₀.1 < m ∧ w₀ ∈ (H_sub i₀).insideVerts ∧
      ∀ w ∈ (F[j₀]'hj₀).leaves, w ≠ w₀ → w ∉ V((H_sub i₀).graph) := by
  -- Step 1: if `v ∈ inside(H_i)` and `u₀ ∉ V(H_i)` are leaves of `F[j₀]`, every other leaf `w ≠ v` is `∉ V(H_i)`.
  have huniq_in : ∀ (i : Fin k) (v u₀ : ℕ), v ∈ (F[j₀]'hj₀).leaves → u₀ ∈ (F[j₀]'hj₀).leaves →
      v ∈ (H_sub i).insideVerts → u₀ ∉ V((H_sub i).graph) →
      ∀ w ∈ (F[j₀]'hj₀).leaves, w ≠ v → w ∉ V((H_sub i).graph) := by
    intro i v u₀ hv hu₀ hvin huout w hw hwv hwHi
    refine hloc.2 j₀ hj₀ w h3 hw (fun i' hi' => ?_)
    obtain ⟨j', hj', v', hv', u', hu', hvin', huout'⟩ := hF.covers i' hi'
    by_cases hjj : j' = j₀
    · subst hjj
      right
      by_cases hii' : i' = i
      · subst hii'
        exact ⟨v, hv, u₀, hu₀, hwv.symm, fun h => huout (h ▸ hwHi), hvin, huout⟩
      · have hv'_ne_w : v' ≠ w := fun h =>
          Set.disjoint_left.mp (hdisj hii') ((H_sub i').insideVerts_subset hvin') (h ▸ hwHi)
        have hv_not_Hi' : v ∉ V((H_sub i').graph) :=
          Set.disjoint_left.mp (hdisj (Ne.symm hii')) ((H_sub i).insideVerts_subset hvin)
        exact ⟨v', hv', v, hv, hv'_ne_w, hwv.symm, hvin', hv_not_Hi'⟩
    · exact Or.inl ⟨j', hj', hjj, v', hv', u', hu', hvin', huout'⟩
  -- Step 2: by local minimality for `w₀`, some `i₀ < m` is NOT covered without `w₀`.
  have hex : ∃ i₀ : Fin k, i₀.1 < m ∧
      (∀ j' (hj' : j' < F.length), j' ≠ j₀ → ¬ (F[j']'hj').Covers (H_sub i₀)) ∧
      ¬ (∃ v ∈ (F[j₀]'hj₀).leaves, ∃ u ∈ (F[j₀]'hj₀).leaves,
        v ≠ w₀ ∧ u ≠ w₀ ∧ v ∈ (H_sub i₀).insideVerts ∧ u ∉ V((H_sub i₀).graph)) := by
    by_contra hall
    refine hloc.2 j₀ hj₀ w₀ h3 hw₀ (fun i hi => ?_)
    by_contra hneither
    exact hall ⟨i, hi, fun j' hj' hne hcov => hneither (Or.inl ⟨j', hj', hne, hcov⟩),
      fun hcov' => hneither (Or.inr hcov')⟩
  obtain ⟨i₀, hi₀_lt, hno_other, hno_er⟩ := hex
  obtain ⟨j_cov, hj_cov, v, hv, u₀, hu₀, hvin, huout⟩ := hF.covers i₀ hi₀_lt
  have hj_eq : j_cov = j₀ := by
    by_contra hne; exact hno_other j_cov hj_cov hne ⟨v, hv, u₀, hu₀, hvin, huout⟩
  subst j_cov
  have huniq := huniq_in i₀ v u₀ hv hu₀ hvin huout
  have hw₀_eq_v : w₀ = v := by
    by_contra hne
    have hnd := (hF.spiders_valid _ (List.getElem_mem hj₀)).leaves_nodup
    -- Since `(F[j₀]'hj₀).leaves` is `Nodup` of length `≥ 3`, there is a 3rd leaf `u'` distinct from `w₀` and `v`.
    have hex3 : ∃ u' ∈ (F[j₀]'hj₀).leaves, u' ≠ w₀ ∧ u' ≠ v := by
      have hcard : 3 ≤ (F[j₀]'hj₀).leaves.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd]; exact h3
      have hw_fin : w₀ ∈ (F[j₀]'hj₀).leaves.toFinset := List.mem_toFinset.mpr hw₀
      have hv_fin : v ∈ (F[j₀]'hj₀).leaves.toFinset.erase w₀ :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, List.mem_toFinset.mpr hv⟩
      have hpos : 0 < (((F[j₀]'hj₀).leaves.toFinset.erase w₀).erase v).card := by
        rw [Finset.card_erase_of_mem hv_fin, Finset.card_erase_of_mem hw_fin]; wr_omega
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
      have hu'1 := Finset.mem_erase.mp hu'
      have hu'2 := Finset.mem_erase.mp hu'1.2
      exact ⟨u', List.mem_toFinset.mp hu'2.2, hu'2.1, hu'1.1⟩
    obtain ⟨u', hu'_leaf, hu'_ne_w, hu'_ne_v⟩ := hex3
    exact hno_er ⟨v, hv, u', hu'_leaf, Ne.symm hne, hu'_ne_w, hvin, huniq u' hu'_leaf hu'_ne_v⟩
  subst hw₀_eq_v
  exact ⟨i₀, hi₀_lt, hvin, huniq⟩

/-- If `H_i₀` is non-dividing in `G'` and uncovered by a valid `RawForest F`, then an escape path
in `offWallGraph G we mz` from `(H_i₀).insideVerts` to `(V(H) \ V(H_i₀)) ∪ rawForestOffWall V(H) F`
internally avoiding `V(H) ∪ rawForestOffWall V(H) F` MUST exist. -/
theorem rawForest_exists_escape_of_uncovered {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    {k : ℕ} {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ V(H_drawn.graph))
    (F : List RawSpider) (i₀ : Fin k)
    (hndiv : GM13.IsNonDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
      H_drawn.toWall (H_sub i₀)) :
    ∃ vs : List ℕ, IsEscapePath (offWallGraph G we mz)
      (H_sub i₀).insideVerts
      ((V(H_drawn.graph) \ V((H_sub i₀).graph)) ∪ rawForestOffWall V(H_drawn.graph) F)
      (V(H_drawn.graph) ∪ rawForestOffWall V(H_drawn.graph) F) vs := by
  rcases exists_offWall_escape_of_nonDividing hG hHG hWE hZ hndiv with
    ⟨ps, hne, hnd, hlen, hhead, hlast, hint, hadj⟩
  let T : Set ℕ := (V(H_drawn.graph) \ V((H_sub i₀).graph)) ∪ rawForestOffWall V(H_drawn.graph) F
  have hex : ∃ q, 0 < q ∧ q < ps.length ∧ ps[q]! ∈ T := by
    refine ⟨ps.length - 1, by wr_omega, by wr_omega, Or.inl ?_⟩
    have hget : ps[ps.length - 1]! = ps.getLastD 0 := by
      rw [getElem!_pos ps (ps.length - 1) (by wr_omega), ← list_getLastD_eq_getElem (by wr_omega)]
    rwa [hget]
  let q := Nat.find hex
  have hq_spec := Nat.find_spec hex
  have hq_min : ∀ r, 0 < r → r < q → ps[r]! ∉ T := fun r hr0 hrq hmem =>
    Nat.find_min hex hrq ⟨hr0, by wr_omega, hmem⟩
  let pref := ps.take (q + 1)
  have hpref_len : 2 ≤ pref.length := by simp [pref]; wr_omega
  have hpref_nd : pref.Nodup := hnd.sublist (List.take_sublist _ _)
  have hvalid := offWallGraph_isValid hG we mz
  have hpref_adj : ∀ i (hi : i + 1 < pref.length),
      hasEdge (offWallGraph G we mz) (pref[i]'(by wr_omega)) (pref[i + 1]'hi) := by
    intro i hi
    simp only [pref, List.length_take] at hi
    simp only [pref, List.getElem_take]
    obtain ⟨e', hj'⟩ := hadj i (by wr_omega)
    exact (hasEdge_iff_exists_fin _ _ _).mpr ⟨e', hj'⟩
  have hpref_lt : ∀ v ∈ pref, v < (offWallGraph G we mz).n := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    by_cases hk1 : k + 1 < pref.length
    · exact (hasEdge_lt hvalid (hpref_adj k hk1)).1
    · have h1 := hpref_adj (k - 1) (by wr_omega)
      have heq : k - 1 + 1 = k := by wr_omega
      exact (hasEdge_lt hvalid (by simpa only [heq] using h1)).2
  have hrev_path := (IsOffWallPath.reverse ⟨hpref_len, hpref_nd, hpref_lt, hpref_adj⟩)
  have hq_pos : 0 < q := hq_spec.1
  have hq_lt : q < ps.length := hq_spec.2.1
  have hpref_eq : pref.length = q + 1 := by simp [pref]; wr_omega
  refine ⟨pref.reverse, hrev_path.1, hrev_path.2.1, hrev_path.2.2.1, ?_, ?_, ?_, hrev_path.2.2.2⟩
  · rw [list_headD_reverse (by wr_omega), list_getLastD_eq_getElem (by wr_omega)]
    have heq : pref.length - 1 = q := by wr_omega
    simp only [pref, heq, List.getElem_take]
    have hqm := hq_spec.2.2
    rwa [getElem!_pos ps q hq_lt] at hqm
  · rw [list_getLastD_reverse (by wr_omega), list_headD_eq_getElem0 (by wr_omega)]
    simp only [pref, List.getElem_take]
    rwa [← list_headD_eq_getElem0 (by wr_omega)]
  · intro i hi0 hi1
    rw [List.length_reverse] at hi1
    have hidx : pref.reverse.getD i 0 = ps[q - i]'(by wr_omega) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; wr_omega), List.getElem_reverse]
      have heq : pref.length - 1 - i = q - i := by wr_omega
      simp only [pref, heq, List.getElem_take]
    rw [hidx]
    have hnotT : ps[q - i]'(by wr_omega) ∉ T := by
      have hqm := hq_min (q - i) (by wr_omega) (by wr_omega)
      rwa [getElem!_pos ps (q - i) (by wr_omega)] at hqm
    have hnotW : ps[q - i]'(by wr_omega) ∉ V(H_drawn.graph) := hint (q - i) (by wr_omega) (by wr_omega) (by wr_omega)
    have hnotF : ps[q - i]'(by wr_omega) ∉ rawForestOffWall V(H_drawn.graph) F := fun hf => hnotT (Or.inr hf)
    refine ⟨?_, hnotT, fun hin => hnotW (hsubV i₀ ((H_sub i₀).insideVerts_subset hin))⟩
    rintro (hw | hf)
    · exact hnotW hw
    · exact hnotF hf

/-! ## 5. The 4 extension cases and 2 pruning steps on `RawForest` -/

def rawForestCase1 (F : List RawSpider) (vs : List ℕ) : List RawSpider :=
  F ++ [RawSpider.two vs]

def rawForestCase2 (F : List RawSpider) (j pos : ℕ) (L vs : List ℕ) : List RawSpider :=
  F.set j (RawSpider.many (L.getD pos 0) [(L.take (pos + 1)).reverse, L.drop pos, vs])

def rawForestCase3 (F : List RawSpider) (j c : ℕ) (rs : List (List ℕ)) (vs : List ℕ) : List RawSpider :=
  F.set j (RawSpider.many c (rs ++ [vs]))

def rawForestCase4 (F : List RawSpider) (j c r pos : ℕ) (rs : List (List ℕ)) (vs : List ℕ) : List RawSpider :=
  let R := rs.getD r []
  (F.set j (RawSpider.dropRay c r rs)) ++ [RawSpider.two ((R.drop pos).reverse ++ vs.tail)]

theorem rawForestCase1_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V) (hm : m < k)
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    {vs : List ℕ}
    (hvs : IsEscapePath G_off (H_sub ⟨m, hm⟩).insideVerts
      ((W_V \ V((H_sub ⟨m, hm⟩).graph)) ∪ rawForestOffWall W_V F)
      (W_V ∪ rawForestOffWall W_V F) vs)
    (hyW : vs.headD 0 ∈ W_V) :
    RawForestValid G_off W_V H_sub (m + 1) (rawForestCase1 F vs) := by
  rcases hvs with ⟨hlen, hnd, hlt, hhead, hlast, hint, hadj⟩
  have hy_out : vs.headD 0 ∉ V((H_sub ⟨m, hm⟩).graph) := by
    rcases hhead with h1 | ⟨S, _, hvS⟩
    · exact h1.2
    · exact (hvS.2 hyW).elim
  have hS_valid : (RawSpider.two vs).Valid G_off W_V := by
    refine ⟨⟨hlen, hnd, hlt, hadj⟩, hyW, hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast), ?_⟩
    intro i hi0 hi1 hW; exact (hint i hi0 hi1).1 (Or.inl hW)
  have hS_disj : ∀ S ∈ F, Disjoint (S.offWallVerts W_V) ((RawSpider.two vs).offWallVerts W_V) := by
    intro S hS; rw [Set.disjoint_left]; intro v hvS hvNew
    rcases List.mem_iff_getElem.mp hvNew.1 with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [← list_headD_eq_getElem0 (by wr_omega)] at hvNew; exact hvNew.2 hyW
    · by_cases hil : i + 1 = vs.length
      · have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        exact hvNew.2 (heq ▸ hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast))
      · have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni; exact hni (Or.inr ⟨S, hS, hvS⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.1 hS with hS | hS
    · exact hF.spiders_valid S hS
    · simp only [List.mem_singleton] at hS; subst hS; exact hS_valid
  · intro i j hi hj hne
    simp only [rawForestCase1, List.length_append, List.length_singleton] at hi hj
    by_cases hiF : i < F.length <;> by_cases hjF : j < F.length
    · simp only [rawForestCase1, List.getElem_append_left hiF, List.getElem_append_left hjF]
      exact hF.pairwise_disj i j hiF hjF hne
    · have hj_eq : j = F.length := by wr_omega
      subst hj_eq
      simp only [rawForestCase1, List.getElem_append_left hiF, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_cons_zero]
      exact hS_disj _ (List.getElem_mem hiF)
    · have hi_eq : i = F.length := by wr_omega
      subst hi_eq
      simp only [rawForestCase1, List.getElem_append_left hjF, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_cons_zero]
      exact (hS_disj _ (List.getElem_mem hjF)).symm
    · wr_omega
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · obtain ⟨j, hj, hcov⟩ := hF.covers i hi_lt
      refine ⟨j, by simp [rawForestCase1]; wr_omega, ?_⟩
      simpa only [rawForestCase1, List.getElem_append_left hj] using hcov
    · have hi_m : i = ⟨m, hm⟩ := Fin.ext hi_eq
      subst hi_m
      refine ⟨F.length, by simp [rawForestCase1], ?_⟩
      simp only [rawForestCase1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨vs.getLastD 0, by simp [RawSpider.leaves], vs.headD 0, by simp [RawSpider.leaves], hlast, hy_out⟩

theorem rawForestCase2_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hm : m < k)
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F)
    (huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub ⟨m, hm⟩))
    {vs : List ℕ}
    (hvs : IsEscapePath G_off (H_sub ⟨m, hm⟩).insideVerts
      ((W_V \ V((H_sub ⟨m, hm⟩).graph)) ∪ rawForestOffWall W_V F)
      (W_V ∪ rawForestOffWall W_V F) vs)
    {j pos : ℕ} {L : List ℕ}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.two L)
    (hpos_lt : pos < L.length) (hy_eq : vs.headD 0 = L[pos]'hpos_lt)
    (hy_notW : vs.headD 0 ∉ W_V) :
    RawForestValid G_off W_V H_sub (m + 1) (rawForestCase2 F j pos L vs) := by
  rcases hvs with ⟨hlen, hnd, hlt, _, hlast, hint, hadj⟩
  have hS_old : (RawSpider.two L).Valid G_off W_V := hFj ▸ hF.spiders_valid _ (List.getElem_mem hj)
  rcases hS_old with ⟨⟨hLlen, hLnd, hLlt, hLadj⟩, hLhead, hLlast, hLint⟩
  have hpos_gt0 : 0 < pos := by
    by_contra h0; have hp0 : pos = 0 := by wr_omega
    subst hp0; rw [← list_headD_eq_getElem0 (by wr_omega)] at hy_eq; exact hy_notW (hy_eq ▸ hLhead)
  have hpos_lt1 : pos + 1 < L.length := by
    by_contra h1
    have hlast_eq : L[pos]'hpos_lt = L.getLastD 0 := by
      rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
    rw [hlast_eq] at hy_eq; exact hy_notW (hy_eq ▸ hLlast)
  have hy_getD : L.getD pos 0 = vs.headD 0 := by rw [List.getD_eq_getElem _ _ hpos_lt, hy_eq]
  wr_set y := L.getD pos 0
  have hy_eq' : y = L[pos]'hpos_lt := by rw [hy_getD, hy_eq]
  have hy_notW' : y ∉ W_V := by rw [hy_getD]; exact hy_notW
  wr_set R0 := (L.take (pos + 1)).reverse
  wr_set R1 := L.drop pos
  have hR0_ray : IsOffWallRay G_off W_V y R0 := by
    refine ⟨(IsOffWallPath.take ⟨hLlen, hLnd, hLlt, hLadj⟩ (by wr_omega) (by wr_omega)).reverse, ?_, hy_notW', ?_, ?_⟩
    · rw [list_headD_reverse (by simp; wr_omega), list_getLastD_eq_getElem (by simp; wr_omega)]
      simp only [List.length_take, List.getElem_take]
      have heq : min (pos + 1) L.length - 1 = pos := by wr_omega
      simp only [heq, hy_eq']
    · rw [list_getLastD_reverse (by simp; wr_omega), list_headD_eq_getElem0 (by simp; wr_omega)]
      simp only [List.getElem_take]
      rwa [← list_headD_eq_getElem0 (by wr_omega)]
    · intro i hi
      simp only [R0, List.length_reverse, List.length_take] at hi
      rw [List.getD_eq_getElem _ _ (by simp [R0]; wr_omega)]
      simp only [R0, List.getElem_reverse, List.length_take, List.getElem_take]
      have hni := hLint (min (pos + 1) L.length - 1 - i) (by wr_omega) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hni
  have hR1_ray : IsOffWallRay G_off W_V y R1 := by
    refine ⟨IsOffWallPath.drop ⟨hLlen, hLnd, hLlt, hLadj⟩ (by wr_omega), ?_, hy_notW', ?_, ?_⟩
    · rw [list_headD_eq_getElem0 (by simp [R1]; wr_omega)]
      simp only [R1, List.getElem_drop, Nat.add_zero, hy_eq']
    · rw [list_getLastD_eq_getElem (by simp [R1]; wr_omega)]
      simp only [R1, List.length_drop, List.getElem_drop]
      have heq : pos + (L.length - pos - 1) = L.length - 1 := by wr_omega
      simp only [heq]
      rwa [← list_getLastD_eq_getElem (by wr_omega)]
    · intro i hi
      simp only [R1, List.length_drop] at hi
      rw [List.getD_eq_getElem _ _ (by simp [R1]; wr_omega)]
      simp only [R1, List.getElem_drop]
      have hni := hLint (pos + i) (by wr_omega) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hni
  have hvs_ray : IsOffWallRay G_off W_V y vs := by
    refine ⟨⟨hlen, hnd, hlt, hadj⟩, hy_getD.symm, hy_notW',
      hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast), ?_⟩
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [List.getD_eq_getElem _ _ (by wr_omega), ← list_headD_eq_getElem0 (by wr_omega)]; exact hy_notW
    · exact fun hW => (hint i (by wr_omega) hi).1 (Or.inl hW)
  have hR0_R1 : ∀ v, v ∈ R0 → v ∈ R1 → v = y := by
    intro v hv0 hv1
    rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hv0) with ⟨a, ha, rfl⟩
    rcases List.mem_iff_getElem.mp hv1 with ⟨b, hb, hab⟩
    simp only [List.length_take] at ha
    simp only [R1, List.length_drop, List.getElem_drop] at hb hab
    simp only [List.getElem_take] at hab ⊢
    have hidx := (List.Nodup.getElem_inj_iff hLnd).mp hab.symm
    have ha_eq : a = pos := by wr_omega
    subst ha_eq; exact hy_eq'.symm
  have hvs_L : ∀ v, v ∈ L → v ∈ vs → v = y := by
    intro v hvL hvvs
    rcases List.mem_iff_getElem.mp hvvs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [← list_headD_eq_getElem0 (by wr_omega), hy_getD]
    · by_cases hil : i + 1 = vs.length
      · exfalso
        have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        rw [heq] at hvL
        exact hloc.no_inside_vert_of_uncovered hsubV hdisj hF huncov j hj (vs.getLastD 0) (hFj.symm ▸ hvL) hlast
      · exfalso
        have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni
        by_cases hvW : vs[i]'hi ∈ W_V
        · exact hni (Or.inl hvW)
        · exact hni (Or.inr ⟨RawSpider.two L, hFj ▸ List.getElem_mem hj, hvL, hvW⟩)
  wr_set S_new := RawSpider.many y [R0, R1, vs]
  have hS_valid : S_new.Valid G_off W_V := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro R hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl
      · exact hR0_ray
      · exact hR1_ray
      · exact hvs_ray
    · intro a b ha hb hab v hva hvb
      simp only [List.length_cons, List.length_nil] at ha hb
      have : a = 0 ∨ a = 1 ∨ a = 2 := by wr_omega
      have : b = 0 ∨ b = 1 ∨ b = 2 := by wr_omega
      rcases ‹a = 0 ∨ a = 1 ∨ a = 2› with rfl | rfl | rfl <;>
        rcases ‹b = 0 ∨ b = 1 ∨ b = 2› with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hR0_R1 v hva hvb
      · exact hvs_L v (List.mem_of_mem_take (List.mem_reverse.mp hva)) hvb
      · exact hR0_R1 v hvb hva
      · exact (hab rfl).elim
      · exact hvs_L v (List.mem_of_mem_drop hva) hvb
      · exact hvs_L v (List.mem_of_mem_take (List.mem_reverse.mp hvb)) hva
      · exact hvs_L v (List.mem_of_mem_drop hvb) hva
      · exact (hab rfl).elim
  have hS_leaves : S_new.leaves = [L.headD 0, L.getLastD 0, vs.getLastD 0] := by
    simp only [S_new, RawSpider.leaves, List.map_cons, List.map_nil]
    congr 1
    · rw [list_getLastD_reverse (by simp; wr_omega), list_headD_eq_getElem0 (by simp; wr_omega)]
      simp only [List.getElem_take]
      exact (list_headD_eq_getElem0 (by wr_omega)).symm
    · congr 1
      rw [list_getLastD_eq_getElem (by simp [R1]; wr_omega)]
      simp only [R1, List.length_drop, List.getElem_drop]
      have heq : pos + (L.length - pos - 1) = L.length - 1 := by wr_omega
      simp only [heq]
      exact (list_getLastD_eq_getElem (by wr_omega)).symm
  have hS_off_sub : S_new.offWallVerts W_V ⊆
      (RawSpider.two L).offWallVerts W_V ∪ {v | v ∈ vs ∧ v ∉ W_V} := by
    intro v ⟨⟨R, hR, hvR⟩, hvW⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact Or.inl ⟨List.mem_of_mem_take (List.mem_reverse.mp hvR), hvW⟩
    · exact Or.inl ⟨List.mem_of_mem_drop hvR, hvW⟩
    · exact Or.inr ⟨hvR, hvW⟩
  have hvs_off_disj : ∀ j' (hj' : j' < F.length), j' ≠ j →
      Disjoint {v | v ∈ vs ∧ v ∉ W_V} ((F[j']'hj').offWallVerts W_V) := by
    intro j' hj' hne; rw [Set.disjoint_left]; intro v ⟨hv_vs, hv_notW⟩ hv_Fj'
    rcases List.mem_iff_getElem.mp hv_vs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : vs[0]'hi ∈ (RawSpider.two L).offWallVerts W_V :=
        ⟨by rw [← list_headD_eq_getElem0 (by wr_omega), hy_eq]; exact List.getElem_mem hpos_lt, hv_notW⟩
      exact Set.disjoint_left.mp (hF.pairwise_disj j j' hj hj' hne.symm) (hFj.symm ▸ h1) hv_Fj'
    · by_cases hil : i + 1 = vs.length
      · have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        exact hv_notW (heq ▸ hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast))
      · have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni; exact hni (Or.inr ⟨F[j']'hj', List.getElem_mem hj', hv_Fj'⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases List.mem_iff_getElem.mp hS with ⟨idx, hidx, rfl⟩
    rw [rawForestCase2, List.length_set] at hidx
    by_cases hidx_j : idx = j
    · subst hidx_j; simp only [rawForestCase2, List.getElem_set_self]; exact hS_valid
    · simp only [rawForestCase2, List.getElem_set_ne (Ne.symm hidx_j)]
      exact hF.spiders_valid _ (List.getElem_mem hidx)
  · intro a b ha hb hab
    have ha' : a < F.length := by simpa [rawForestCase2] using ha
    have hb' : b < F.length := by simpa [rawForestCase2] using hb
    by_cases haj : a = j <;> by_cases hbj : b = j
    · wr_omega
    · subst haj
      simp only [rawForestCase2, List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
      have hpw := hF.pairwise_disj a b ha' hb' hab; rw [hFj] at hpw
      exact Set.disjoint_of_subset_left hS_off_sub
        (Set.disjoint_union_left.mpr ⟨hpw, hvs_off_disj b hb' (Ne.symm hab)⟩)
    · subst hbj
      simp only [rawForestCase2, List.getElem_set_self, List.getElem_set_ne (Ne.symm haj)]
      have hpw := hF.pairwise_disj b a hb' ha' hab.symm; rw [hFj] at hpw
      exact (Set.disjoint_of_subset_left hS_off_sub
        (Set.disjoint_union_left.mpr ⟨hpw, hvs_off_disj a ha' hab⟩)).symm
    · simp only [rawForestCase2, List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
      exact hF.pairwise_disj a b ha' hb' hab
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · obtain ⟨idx, hidx, v, hv, u, hu, hvin, huout⟩ := hF.covers i hi_lt
      refine ⟨idx, by simp [rawForestCase2]; wr_omega, ?_⟩
      by_cases hidx_j : idx = j
      · subst hidx_j
        simp only [rawForestCase2, List.getElem_set_self]
        rw [hFj] at hv hu
        refine ⟨v, ?_, u, ?_, hvin, huout⟩
        · change v ∈ S_new.leaves; rw [hS_leaves]
          simp only [RawSpider.leaves, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
        · change u ∈ S_new.leaves; rw [hS_leaves]
          simp only [RawSpider.leaves, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; tauto
      · simp only [rawForestCase2, List.getElem_set_ne (Ne.symm hidx_j)]
        exact ⟨v, hv, u, hu, hvin, huout⟩
    · have hi_m : i = ⟨m, hm⟩ := Fin.ext hi_eq
      subst hi_m
      obtain ⟨u, huL, huOut⟩ := hloc.spider_has_leaf_outside hdisj hF hj ⟨m, hm⟩
      rw [hFj] at huL
      refine ⟨j, by simp [rawForestCase2]; wr_omega, ?_⟩
      simp only [rawForestCase2, List.getElem_set_self]
      refine ⟨vs.getLastD 0, ?_, u, ?_, hlast, huOut⟩
      · change vs.getLastD 0 ∈ S_new.leaves; rw [hS_leaves]; simp
      · change u ∈ S_new.leaves; rw [hS_leaves]
        simp only [RawSpider.leaves, List.mem_cons, List.not_mem_nil, or_false] at huL ⊢; tauto

theorem rawForestCase3_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hm : m < k)
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F)
    (huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub ⟨m, hm⟩))
    {vs : List ℕ}
    (hvs : IsEscapePath G_off (H_sub ⟨m, hm⟩).insideVerts
      ((W_V \ V((H_sub ⟨m, hm⟩).graph)) ∪ rawForestOffWall W_V F)
      (W_V ∪ rawForestOffWall W_V F) vs)
    {j c : ℕ} {rs : List (List ℕ)}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs)
    (hy_eq : vs.headD 0 = c) :
    RawForestValid G_off W_V H_sub (m + 1) (rawForestCase3 F j c rs vs) := by
  rcases hvs with ⟨hlen, hnd, hlt, _, hlast, hint, hadj⟩
  have hS_old : (RawSpider.many c rs).Valid G_off W_V := hFj ▸ hF.spiders_valid _ (List.getElem_mem hj)
  rcases hS_old with ⟨h3, hrays, hray_disj⟩
  have hc_notW : c ∉ W_V := (hrays (rs[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))).2.2.1
  have hvs_ray : IsOffWallRay G_off W_V c vs := by
    refine ⟨⟨hlen, hnd, hlt, hadj⟩, hy_eq, hc_notW,
      hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast), ?_⟩
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [List.getD_eq_getElem _ _ (by wr_omega), ← list_headD_eq_getElem0 (by wr_omega), hy_eq]; exact hc_notW
    · exact fun hW => (hint i (by wr_omega) hi).1 (Or.inl hW)
  have hvs_rs : ∀ R ∈ rs, ∀ v, v ∈ R → v ∈ vs → v = c := by
    intro R hR v hvR hvvs
    rcases List.mem_iff_getElem.mp hvvs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [← list_headD_eq_getElem0 (by wr_omega), hy_eq]
    · by_cases hil : i + 1 = vs.length
      · exfalso
        have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        rw [heq] at hvR
        exact hloc.no_inside_vert_of_uncovered hsubV hdisj hF huncov j hj (vs.getLastD 0)
          (hFj.symm ▸ ⟨R, hR, hvR⟩) hlast
      · exfalso
        have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni
        by_cases hvW : vs[i]'hi ∈ W_V
        · exact hni (Or.inl hvW)
        · exact hni (Or.inr ⟨RawSpider.many c rs, hFj ▸ List.getElem_mem hj, ⟨R, hR, hvR⟩, hvW⟩)
  wr_set S_new := RawSpider.many c (rs ++ [vs])
  have hS_valid : S_new.Valid G_off W_V := by
    refine ⟨by simp; wr_omega, ?_, ?_⟩
    · intro R hR
      rcases List.mem_append.1 hR with hR | hR
      · exact hrays R hR
      · simp only [List.mem_singleton] at hR; subst hR; exact hvs_ray
    · intro a b ha hb hab v hva hvb
      simp only [List.length_append, List.length_singleton] at ha hb
      by_cases haR : a < rs.length <;> by_cases hbR : b < rs.length
      · rw [List.getElem_append_left haR] at hva; rw [List.getElem_append_left hbR] at hvb
        exact hray_disj a b haR hbR hab v hva hvb
      · have hb_eq : b = rs.length := by wr_omega
        subst hb_eq
        rw [List.getElem_append_left haR] at hva
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hvb
        exact hvs_rs _ (List.getElem_mem haR) v hva hvb
      · have ha_eq : a = rs.length := by wr_omega
        subst ha_eq
        rw [List.getElem_append_left hbR] at hvb
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hva
        exact hvs_rs _ (List.getElem_mem hbR) v hvb hva
      · wr_omega
  have hS_off_sub : S_new.offWallVerts W_V ⊆
      (RawSpider.many c rs).offWallVerts W_V ∪ {v | v ∈ vs ∧ v ∉ W_V} := by
    intro v ⟨⟨R, hR, hvR⟩, hvW⟩
    rcases List.mem_append.1 hR with hR | hR
    · exact Or.inl ⟨⟨R, hR, hvR⟩, hvW⟩
    · simp only [List.mem_singleton] at hR; subst hR; exact Or.inr ⟨hvR, hvW⟩
  have hvs_off_disj : ∀ j' (hj' : j' < F.length), j' ≠ j →
      Disjoint {v | v ∈ vs ∧ v ∉ W_V} ((F[j']'hj').offWallVerts W_V) := by
    intro j' hj' hne; rw [Set.disjoint_left]; intro v ⟨hv_vs, hv_notW⟩ hv_Fj'
    rcases List.mem_iff_getElem.mp hv_vs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hc_in : c ∈ (RawSpider.many c rs).offWallVerts W_V := by
        refine ⟨⟨rs[0]'(by wr_omega), List.getElem_mem (by wr_omega), ?_⟩, hc_notW⟩
        have hr0 := hrays (rs[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))
        rw [← hr0.2.1, list_headD_eq_getElem0 (by have := hr0.1.1; wr_omega)]; exact List.getElem_mem _
      have heq : vs[0]'hi = c := by rw [← list_headD_eq_getElem0 (by wr_omega), hy_eq]
      have hc_in' : vs[0]'hi ∈ (F[j]'hj).offWallVerts W_V := by rw [hFj, heq]; exact hc_in
      exact Set.disjoint_left.mp (hF.pairwise_disj j j' hj hj' hne.symm) hc_in' hv_Fj'
    · by_cases hil : i + 1 = vs.length
      · have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        exact hv_notW (heq ▸ hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast))
      · have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni; exact hni (Or.inr ⟨F[j']'hj', List.getElem_mem hj', hv_Fj'⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases List.mem_iff_getElem.mp hS with ⟨idx, hidx, rfl⟩
    rw [rawForestCase3, List.length_set] at hidx
    by_cases hidx_j : idx = j
    · subst hidx_j; simp only [rawForestCase3, List.getElem_set_self]; exact hS_valid
    · simp only [rawForestCase3, List.getElem_set_ne (Ne.symm hidx_j)]
      exact hF.spiders_valid _ (List.getElem_mem hidx)
  · intro a b ha hb hab
    have ha' : a < F.length := by simpa [rawForestCase3] using ha
    have hb' : b < F.length := by simpa [rawForestCase3] using hb
    by_cases haj : a = j <;> by_cases hbj : b = j
    · wr_omega
    · subst haj
      simp only [rawForestCase3, List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
      have hpw := hF.pairwise_disj a b ha' hb' hab; rw [hFj] at hpw
      exact Set.disjoint_of_subset_left hS_off_sub
        (Set.disjoint_union_left.mpr ⟨hpw, hvs_off_disj b hb' (Ne.symm hab)⟩)
    · subst hbj
      simp only [rawForestCase3, List.getElem_set_self, List.getElem_set_ne (Ne.symm haj)]
      have hpw := hF.pairwise_disj b a hb' ha' hab.symm; rw [hFj] at hpw
      exact (Set.disjoint_of_subset_left hS_off_sub
        (Set.disjoint_union_left.mpr ⟨hpw, hvs_off_disj a ha' hab⟩)).symm
    · simp only [rawForestCase3, List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
      exact hF.pairwise_disj a b ha' hb' hab
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · obtain ⟨idx, hidx, v, hv, u, hu, hvin, huout⟩ := hF.covers i hi_lt
      refine ⟨idx, by simp [rawForestCase3]; wr_omega, ?_⟩
      by_cases hidx_j : idx = j
      · subst hidx_j
        simp only [rawForestCase3, List.getElem_set_self]
        rw [hFj] at hv hu
        refine ⟨v, ?_, u, ?_, hvin, huout⟩
        · simp only [RawSpider.leaves, List.map_append, List.mem_append]; exact Or.inl hv
        · simp only [RawSpider.leaves, List.map_append, List.mem_append]; exact Or.inl hu
      · simp only [rawForestCase3, List.getElem_set_ne (Ne.symm hidx_j)]
        exact ⟨v, hv, u, hu, hvin, huout⟩
    · have hi_m : i = ⟨m, hm⟩ := Fin.ext hi_eq
      subst hi_m
      obtain ⟨u, huL, huOut⟩ := hloc.spider_has_leaf_outside hdisj hF hj ⟨m, hm⟩
      rw [hFj] at huL
      refine ⟨j, by simp [rawForestCase3]; wr_omega, ?_⟩
      simp only [rawForestCase3, List.getElem_set_self]
      refine ⟨vs.getLastD 0, by simp [RawSpider.leaves], u, ?_, hlast, huOut⟩
      simp only [RawSpider.leaves, List.map_append, List.mem_append]; exact Or.inl huL

theorem rawForestCase4_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hm : m < k)
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F)
    (huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub ⟨m, hm⟩))
    {vs : List ℕ}
    (hvs : IsEscapePath G_off (H_sub ⟨m, hm⟩).insideVerts
      ((W_V \ V((H_sub ⟨m, hm⟩).graph)) ∪ rawForestOffWall W_V F)
      (W_V ∪ rawForestOffWall W_V F) vs)
    {j c r pos : ℕ} {rs : List (List ℕ)}
    (hj : j < F.length) (hFj : F[j]'hj = RawSpider.many c rs)
    (hr : r < rs.length)
    (hpos_lt : pos < (rs[r]'hr).length)
    (hy_eq : vs.headD 0 = (rs[r]'hr)[pos]'hpos_lt)
    (hy_ne_c : vs.headD 0 ≠ c) (hy_notW : vs.headD 0 ∉ W_V) :
    RawForestValid G_off W_V H_sub (m + 1) (rawForestCase4 F j c r pos rs vs) := by
  rcases hvs with ⟨hlen, hnd, hlt, _, hlast, hint, hadj⟩
  have hS_old : (RawSpider.many c rs).Valid G_off W_V := hFj ▸ hF.spiders_valid _ (List.getElem_mem hj)
  rcases hS_old with ⟨h3, hrays, hray_disj⟩
  wr_set R := rs[r]'hr
  have hR_getD : rs.getD r [] = R := List.getD_eq_getElem rs [] hr
  have hR_ray : IsOffWallRay G_off W_V c R := hrays R (List.getElem_mem hr)
  rcases hR_ray with ⟨hRpath, hRhead, hc_notW, hRlast, hRint⟩
  have hpos_gt0 : 0 < pos := by
    by_contra h0; have hp0 : pos = 0 := by wr_omega
    subst hp0; rw [← list_headD_eq_getElem0 (by have := hRpath.1; wr_omega), hRhead] at hy_eq
    exact hy_ne_c hy_eq
  have hpos_lt1 : pos + 1 < R.length := by
    by_contra h1
    have hlast_eq : R[pos]'hpos_lt = R.getLastD 0 := by
      rw [list_getLastD_eq_getElem (by have := hRpath.1; wr_omega)]; congr 1; wr_omega
    rw [hlast_eq] at hy_eq; exact hy_notW (hy_eq ▸ hRlast)
  have hvs_rs : ∀ R' ∈ rs, ∀ v, v ∈ R' → v ∈ vs → v = vs.headD 0 := by
    intro R' hR' v hvR' hvvs
    rcases List.mem_iff_getElem.mp hvvs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; rw [← list_headD_eq_getElem0 (by wr_omega)]
    · by_cases hil : i + 1 = vs.length
      · exfalso
        have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        rw [heq] at hvR'
        exact hloc.no_inside_vert_of_uncovered hsubV hdisj hF huncov j hj (vs.getLastD 0)
          (hFj.symm ▸ ⟨R', hR', hvR'⟩) hlast
      · exfalso
        have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni
        by_cases hvW : vs[i]'hi ∈ W_V
        · exact hni (Or.inl hvW)
        · exact hni (Or.inr ⟨RawSpider.many c rs, hFj ▸ List.getElem_mem hj, ⟨R', hR', hvR'⟩, hvW⟩)
  -- Properties of `S_j' = dropRay c r rs`
  wr_set rs' := swapPop rs r
  wr_set S_j' := RawSpider.dropRay c r rs
  obtain ⟨hSj'_valid, hSj'_leaves, hSj'_verts, hrs'_disj_R, hSj'_sub_old⟩ :=
    RawSpider.dropRay_spec ⟨h3, hrays, hray_disj⟩ hr
  -- New 2-leaf spider `S_new = two ((R.drop pos).reverse ++ vs.tail)`
  wr_set Rtail := (R.drop pos).reverse
  wr_set L_new := Rtail ++ vs.tail
  wr_set S_new := RawSpider.two L_new
  have hRtail_path : IsOffWallPath G_off Rtail := (hRpath.drop (by wr_omega)).reverse
  have hRtail_last : Rtail.getLastD 0 = vs.headD 0 := by
    rw [list_getLastD_reverse (by simp; wr_omega), list_headD_eq_getElem0 (by simp; wr_omega)]
    simp only [List.getElem_drop, Nat.add_zero]
    exact hy_eq.symm
  have hRtail_head : Rtail.headD 0 = R.getLastD 0 := by
    rw [list_headD_reverse (by simp; wr_omega), list_getLastD_eq_getElem (by simp; wr_omega)]
    simp only [List.length_drop, List.getElem_drop]
    have heq : pos + (R.length - pos - 1) = R.length - 1 := by wr_omega
    simp only [heq]
    exact (list_getLastD_eq_getElem (by have := hRpath.1; wr_omega)).symm
  have hLnew_path : IsOffWallPath G_off L_new :=
    IsOffWallPath.append_tail hRtail_path ⟨hlen, hnd, hlt, hadj⟩ hRtail_last
      (fun x hx1 hx2 => hvs_rs R (List.getElem_mem hr) x (List.mem_of_mem_drop (List.mem_reverse.mp hx1)) hx2)
  have hLnew_head : L_new.headD 0 = R.getLastD 0 := by
    rw [IsOffWallPath.append_tail_headD (by have := hRtail_path.1; wr_omega), hRtail_head]
  have hLnew_last : L_new.getLastD 0 = vs.getLastD 0 :=
    IsOffWallPath.append_tail_getLastD hlen
  have hSnew_valid : S_new.Valid G_off W_V := by
    refine ⟨hLnew_path, hLnew_head ▸ hRlast,
      hLnew_last ▸ hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast), ?_⟩
    intro i hi0 hi1 hvW
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hvW
    by_cases hiR : i < Rtail.length
    · rw [List.getElem_append_left hiR] at hvW
      simp only [Rtail, List.getElem_reverse, List.length_drop, List.getElem_drop] at hvW
      have hni := hRint (pos + (R.length - pos - 1 - i)) (by wr_omega)
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at hni; exact hni hvW
    · rw [List.getElem_append_right (by wr_omega)] at hvW
      cases hveq : vs with
      | nil => simp [hveq] at hlen
      | cons v0 vt =>
        simp only [hveq, List.tail_cons] at hvW hi1
        have hidx : i - Rtail.length + 1 < vs.length := by
          simp only [L_new, hveq, List.tail_cons, List.length_append, List.length_cons] at hi1 ⊢; wr_omega
        have hni := (hint (i - Rtail.length + 1) (by wr_omega) (by
          simp only [L_new, hveq, List.tail_cons, List.length_append, List.length_cons] at hi1 ⊢; wr_omega)).1
        rw [List.getD_eq_getElem _ _ hidx] at hni
        simp only [hveq, List.getElem_cons_succ] at hni
        exact hni (Or.inl hvW)
  have hR_drop_not_c : c ∉ R.drop pos := by
    intro hc_in
    rcases List.mem_iff_getElem.mp hc_in with ⟨t, ht, hct⟩
    simp only [List.length_drop, List.getElem_drop] at ht hct
    have h0 : R[0]'(by have := hRpath.1; wr_omega) = c := by
      rw [← list_headD_eq_getElem0 (by have := hRpath.1; wr_omega), hRhead]
    have := (List.Nodup.getElem_inj_iff hRpath.2.1).mp (hct.trans h0.symm); wr_omega
  have hSj'_Snew_disj : Disjoint (S_j'.offWallVerts W_V) (S_new.offWallVerts W_V) := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    rw [RawSpider.offWallVerts, hSj'_verts] at hv1
    rcases hv1 with ⟨⟨Q, hQ, hvQ⟩, _⟩
    rcases List.mem_iff_getElem.mp hQ with ⟨a, ha, rfl⟩
    rcases List.mem_append.1 hv2.1 with hvR | hvvs
    · have hvR_drop : v ∈ R.drop pos := List.mem_reverse.mp hvR
      exact hR_drop_not_c ((hrs'_disj_R a ha v hvQ (List.mem_of_mem_drop hvR_drop)) ▸ hvR_drop)
    · have hveq : v = vs.headD 0 :=
        hvs_rs _ (mem_of_mem_swapPop hr (List.getElem_mem ha)) v hvQ (List.mem_of_mem_tail hvvs)
      have hvc : v = c := hrs'_disj_R a ha v hvQ (by rw [hveq, hy_eq]; exact List.getElem_mem hpos_lt)
      exact hy_ne_c (hveq.symm.trans hvc)
  have hSnew_sub_old_vs : S_new.offWallVerts W_V ⊆
      (RawSpider.many c rs).offWallVerts W_V ∪ {v | v ∈ vs ∧ v ∉ W_V} := by
    intro v ⟨hv, hv_notW⟩
    rcases List.mem_append.1 hv with hvR | hvvs
    · exact Or.inl ⟨⟨R, List.getElem_mem hr, List.mem_of_mem_drop (List.mem_reverse.mp hvR)⟩, hv_notW⟩
    · exact Or.inr ⟨List.mem_of_mem_tail hvvs, hv_notW⟩
  have hvs_off_disj : ∀ j' (hj' : j' < F.length), j' ≠ j →
      Disjoint {v | v ∈ vs ∧ v ∉ W_V} ((F[j']'hj').offWallVerts W_V) := by
    intro j' hj' hne; rw [Set.disjoint_left]; intro v ⟨hv_vs, hv_notW⟩ hv_Fj'
    rcases List.mem_iff_getElem.mp hv_vs with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : vs[0]'hi ∈ (RawSpider.many c rs).offWallVerts W_V :=
        ⟨⟨R, List.getElem_mem hr, by rw [← list_headD_eq_getElem0 (by wr_omega), hy_eq]; exact List.getElem_mem hpos_lt⟩, hv_notW⟩
      exact Set.disjoint_left.mp (hF.pairwise_disj j j' hj hj' hne.symm) (hFj.symm ▸ h1) hv_Fj'
    · by_cases hil : i + 1 = vs.length
      · have heq : vs[i]'hi = vs.getLastD 0 := by rw [list_getLastD_eq_getElem (by wr_omega)]; congr 1; wr_omega
        exact hv_notW (heq ▸ hsubV ⟨m, hm⟩ ((H_sub ⟨m, hm⟩).insideVerts_subset hlast))
      · have hni := (hint i (by wr_omega) (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ hi] at hni; exact hni (Or.inr ⟨F[j']'hj', List.getElem_mem hj', hv_Fj'⟩)
  -- Local minimality at step `m` gives every leaf of `F[j]` its own unique covered subwall `i' < m`!
  have h3_F : 3 ≤ (F[j]'hj).leaves.length := by rw [hFj]; simp [RawSpider.leaves]; exact h3
  have hall_ess : ∀ w ∈ (F[j]'hj).leaves,
      ∃ i₀ : Fin k, i₀.1 < m ∧ w ∈ (H_sub i₀).insideVerts ∧
        ∀ u ∈ (F[j]'hj).leaves, u ≠ w → u ∉ V((H_sub i₀).graph) :=
    fun w hw => hloc.leaf_unique_subwall_of_three hdisj hF hj h3_F hw
  have hcase4_eq : rawForestCase4 F j c r pos rs vs = (F.set j S_j') ++ [S_new] := by
    simp only [rawForestCase4, hR_getD, S_j', S_new, L_new, Rtail]
  rw [hcase4_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.1 hS with hS | hS
    · rcases List.mem_iff_getElem.mp hS with ⟨idx, hidx, rfl⟩
      rw [List.length_set] at hidx
      by_cases hidx_j : idx = j
      · subst hidx_j; simp only [List.getElem_set_self]; exact hSj'_valid
      · simp only [List.getElem_set_ne (Ne.symm hidx_j)]; exact hF.spiders_valid _ (List.getElem_mem hidx)
    · simp only [List.mem_singleton] at hS; subst hS; exact hSnew_valid
  · intro a b ha hb hab
    simp only [List.length_append, List.length_set, List.length_singleton] at ha hb
    by_cases haF : a < F.length <;> by_cases hbF : b < F.length
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      by_cases haj : a = j <;> by_cases hbj : b = j
      · wr_omega
      · subst haj
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
        exact Set.disjoint_of_subset_left hSj'_sub_old (hFj ▸ hF.pairwise_disj a b haF hbF hab)
      · subst hbj
        simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm haj)]
        exact (Set.disjoint_of_subset_left hSj'_sub_old (hFj ▸ hF.pairwise_disj b a hbF haF hab.symm)).symm
      · simp only [List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
        exact hF.pairwise_disj a b haF hbF hab
    · have hb_eq : b = F.length := by wr_omega
      subst hb_eq
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
      by_cases haj : a = j
      · subst haj; simp only [List.getElem_set_self]; exact hSj'_Snew_disj
      · simp only [List.getElem_set_ne (Ne.symm haj)]
        exact (Set.disjoint_of_subset_left hSnew_sub_old_vs
          (Set.disjoint_union_left.mpr ⟨hFj ▸ hF.pairwise_disj j a hj haF (Ne.symm haj),
            hvs_off_disj a haF haj⟩)).symm
    · have ha_eq : a = F.length := by wr_omega
      subst ha_eq
      rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; wr_omega)]
      simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
      by_cases hbj : b = j
      · subst hbj; simp only [List.getElem_set_self]; exact hSj'_Snew_disj.symm
      · simp only [List.getElem_set_ne (Ne.symm hbj)]
        exact Set.disjoint_of_subset_left hSnew_sub_old_vs
          (Set.disjoint_union_left.mpr ⟨hFj ▸ hF.pairwise_disj j b hj hbF (Ne.symm hbj),
            hvs_off_disj b hbF hbj⟩)
    · wr_omega
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
    · obtain ⟨idx, hidx, v, hv, u, hu, hvin, huout⟩ := hF.covers i hi_lt
      by_cases hidx_j : idx = j
      · subst hidx_j
        by_cases hv_R : v = R.getLastD 0
        · refine ⟨F.length, by simp, ?_⟩
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
          have hneq : i ≠ ⟨m, hm⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; wr_omega
          exact ⟨R.getLastD 0, by simp only [S_new, RawSpider.leaves, hLnew_head, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl trivial,
            vs.getLastD 0, by simp only [S_new, RawSpider.leaves, hLnew_last, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr trivial,
            hv_R ▸ hvin, Set.disjoint_left.mp (hdisj hneq.symm) ((H_sub ⟨m, hm⟩).insideVerts_subset hlast)⟩
        · have hv_in_j' : v ∈ S_j'.leaves := by
            rw [hSj'_leaves]
            rw [hFj] at hv
            simp only [RawSpider.leaves, List.mem_map] at hv ⊢
            rcases hv with ⟨Q, hQ, rfl⟩
            rcases List.mem_iff_getElem.mp hQ with ⟨a, ha, rfl⟩
            have har : a ≠ r := fun h => hv_R (by subst h; rfl)
            exact ⟨rs[a]'ha, mem_swapPop_of_getElem_ne hr ha har, rfl⟩
          -- Since `S_j'` has `≥ 2` distinct leaves, pick `u' ∈ S_j'.leaves` with `u' ≠ v`.
          have hlen2 : 2 ≤ S_j'.leaves.length := hSj'_valid.leaves_length_ge_two
          have hnd2 : S_j'.leaves.Nodup := hSj'_valid.leaves_nodup
          have hex_u' : ∃ u' ∈ S_j'.leaves, u' ≠ v := by
            by_cases h0 : S_j'.leaves[0]'(by wr_omega) = v
            · refine ⟨S_j'.leaves[1]'(by wr_omega), List.getElem_mem _, fun h1 => ?_⟩
              have := (List.Nodup.getElem_inj_iff hnd2).mp (h1.trans h0.symm); wr_omega
            · exact ⟨S_j'.leaves[0]'(by wr_omega), List.getElem_mem _, h0⟩
          obtain ⟨u', hu'_leaf, hu'_ne_v⟩ := hex_u'
          have hu'_old : u' ∈ (F[idx]'hidx).leaves := by
            rw [hFj]; rw [hSj'_leaves] at hu'_leaf
            simp only [RawSpider.leaves, List.mem_map] at hu'_leaf ⊢
            rcases hu'_leaf with ⟨Q, hQ, rfl⟩; exact ⟨Q, mem_of_mem_swapPop hr hQ, rfl⟩
          -- By `hall_ess` on `v`, `v` belongs to some `H_{i_v}` (which must equal `i` by `hdisj`),
          -- and every other leaf `u' ≠ v` lies outside `V(H_{i_v}) = V(H_i)`!
          obtain ⟨i_v, _, hv_in_iv, huniq_v⟩ := hall_ess v hv
          have hiv_eq : i_v = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) ((H_sub i_v).insideVerts_subset hv_in_iv)
              ((H_sub i).insideVerts_subset hvin)
          subst hiv_eq
          refine ⟨idx, by simp; wr_omega, ?_⟩
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_set_self]
          exact ⟨v, hv_in_j', u', hu'_leaf, hvin, huniq_v u' hu'_old hu'_ne_v⟩
      · refine ⟨idx, by simp; wr_omega, ?_⟩
        rw [List.getElem_append_left (by simp; wr_omega), List.getElem_set_ne (Ne.symm hidx_j)]
        exact ⟨v, hv, u, hu, hvin, huout⟩
    · have hi_m : i = ⟨m, hm⟩ := Fin.ext hi_eq
      subst hi_m
      have hR_leaf : R.getLastD 0 ∈ (F[j]'hj).leaves := by
        rw [hFj]; simp only [RawSpider.leaves, List.mem_map]; exact ⟨R, List.getElem_mem hr, rfl⟩
      obtain ⟨i₀, hi₀_lt, hR_in_i₀, _⟩ := hall_ess (R.getLastD 0) hR_leaf
      have hi₀_ne_m : i₀ ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; wr_omega
      have hR_out : R.getLastD 0 ∉ V((H_sub ⟨m, hm⟩).graph) :=
        Set.disjoint_left.mp (hdisj hi₀_ne_m) ((H_sub i₀).insideVerts_subset hR_in_i₀)
      refine ⟨F.length, by simp, ?_⟩
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨vs.getLastD 0, by simp only [S_new, RawSpider.leaves, hLnew_last, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr trivial,
        R.getLastD 0, by simp only [S_new, RawSpider.leaves, hLnew_head, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl trivial, hlast, hR_out⟩

/-- Pruning step 1: delete a redundant spider `j₀` via `swapPop F j₀`. -/
theorem rawForestEraseSpider_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    {j₀ : ℕ} (hj₀ : j₀ < F.length)
    (hred : ∀ i : Fin k, i.1 < m → ∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ j₀ ∧ (F[j']'hj').Covers (H_sub i)) :
    RawForestValid G_off W_V H_sub m (swapPop F j₀) := by
  refine ⟨fun S hS => hF.spiders_valid S (mem_of_mem_swapPop hj₀ hS), ?_, ?_⟩
  · intro a b ha hb hab
    rw [swapPop_length] at ha hb
    rw [swapPop_getElem_eq_swapPopIdx hj₀ ha, swapPop_getElem_eq_swapPopIdx hj₀ hb]
    exact hF.pairwise_disj _ _ (swapPopIdx_lt hj₀ ha) (swapPopIdx_lt hj₀ hb)
      (fun h => hab (swapPopIdx_inj ha hb h))
  · intro i hi
    obtain ⟨j', hj', hne, hcov⟩ := hred i hi
    by_cases hlast : j' + 1 = F.length
    · refine ⟨j₀, by rw [swapPop_length]; wr_omega, ?_⟩
      have hget := swapPop_getElem_self (xs := F) (idx := j₀) (by wr_omega)
      have heq : F.length - 1 = j' := by wr_omega
      simp only [heq] at hget; rwa [hget]
    · refine ⟨j', by rw [swapPop_length]; wr_omega, ?_⟩
      rwa [swapPop_getElem_of_ne hj₀ (by wr_omega) hne]

/-- Pruning step 2: delete a redundant ray `r` from a `≥ 3`-leaf spider `F[j₀] = many c rs`
via `F.set j₀ (RawSpider.dropRay c r rs)`. -/
theorem rawForestEraseLeaf_valid {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    {F : List RawSpider} (hF : RawForestValid G_off W_V H_sub m F)
    {j₀ c r : ℕ} {rs : List (List ℕ)}
    (hj₀ : j₀ < F.length) (hFj : F[j₀]'hj₀ = RawSpider.many c rs) (hr : r < rs.length)
    (hred : ∀ i : Fin k, i.1 < m →
      (∃ (j' : ℕ) (hj' : j' < F.length), j' ≠ j₀ ∧ (F[j']'hj').Covers (H_sub i)) ∨
      (∃ v ∈ (F[j₀]'hj₀).leaves, ∃ u ∈ (F[j₀]'hj₀).leaves,
        v ≠ (rs[r]'hr).getLastD 0 ∧ u ≠ (rs[r]'hr).getLastD 0 ∧
        v ∈ (H_sub i).insideVerts ∧ u ∉ V((H_sub i).graph))) :
    RawForestValid G_off W_V H_sub m (F.set j₀ (RawSpider.dropRay c r rs)) := by
  have hS_old : (RawSpider.many c rs).Valid G_off W_V := hFj ▸ hF.spiders_valid _ (List.getElem_mem hj₀)
  obtain ⟨hSj'_valid, hSj'_leaves, _, _, hSj'_sub⟩ := RawSpider.dropRay_spec hS_old hr
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases List.mem_iff_getElem.mp hS with ⟨idx, hidx, rfl⟩
    rw [List.length_set] at hidx
    by_cases hidx_j : idx = j₀
    · subst hidx_j; simp only [List.getElem_set_self]; exact hSj'_valid
    · simp only [List.getElem_set_ne (Ne.symm hidx_j)]; exact hF.spiders_valid _ (List.getElem_mem hidx)
  · intro a b ha hb hab
    have ha' : a < F.length := by simpa using ha
    have hb' : b < F.length := by simpa using hb
    by_cases haj : a = j₀ <;> by_cases hbj : b = j₀
    · wr_omega
    · subst haj
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbj)]
      have hpw := hF.pairwise_disj a b ha' hb' hab; rw [hFj] at hpw
      exact Set.disjoint_of_subset_left hSj'_sub hpw
    · subst hbj
      simp only [List.getElem_set_self, List.getElem_set_ne (Ne.symm haj)]
      have hpw := hF.pairwise_disj b a hb' ha' hab.symm; rw [hFj] at hpw
      exact (Set.disjoint_of_subset_left hSj'_sub hpw).symm
    · simp only [List.getElem_set_ne (Ne.symm haj), List.getElem_set_ne (Ne.symm hbj)]
      exact hF.pairwise_disj a b ha' hb' hab
  · intro i hi
    rcases hred i hi with ⟨j', hj', hne, hcov⟩ | ⟨v, hv, u, hu, hvn, hun, hvin, huout⟩
    · refine ⟨j', by simp; wr_omega, ?_⟩
      rwa [List.getElem_set_ne (Ne.symm hne)]
    · refine ⟨j₀, by simp; wr_omega, ?_⟩
      rw [List.getElem_set_self]
      have hmem_drop : ∀ x ∈ (F[j₀]'hj₀).leaves, x ≠ (rs[r]'hr).getLastD 0 →
          x ∈ (RawSpider.dropRay c r rs).leaves := by
        intro x hx hxne
        rw [hSj'_leaves]; rw [hFj] at hx
        simp only [RawSpider.leaves, List.mem_map] at hx ⊢
        rcases hx with ⟨Q, hQ, rfl⟩
        rcases List.mem_iff_getElem.mp hQ with ⟨a, ha, rfl⟩
        have har : a ≠ r := fun h => hxne (by subst h; rfl)
        exact ⟨rs[a]'ha, mem_swapPop_of_getElem_ne hr ha har, rfl⟩
      exact ⟨v, hmem_drop v hv hvn, u, hmem_drop u hu hun, hvin, huout⟩

/-! ## 6. Soundness & Completeness: extracting a certified `(l, m)`-star center from `RawForest` -/

/-- Lift `IsLMStarOver G' H_drawn l mStar S v` from a subgraph `G' ≤ G` to `G`. -/
lemma isLMStarOver_mono_graph {α β : Type*} {G' G : _root_.Graph α β} {H : GM13.DrawnWall α β}
    {l mStar : ℕ} {S : _root_.Graph α β} {v : α}
    (hle : G' ≤ G) (hstar : IsLMStarOver G' H l mStar S v) :
    ∃ S' : _root_.Graph α β, IsLMStarOver G H l mStar S' v := by
  rcases hstar with ⟨hl, hHG', hvG', P, u, _, hP, hPdisj, hdist⟩
  refine ⟨subgraphSUnion G (Set.range P), ⟨hl, hHG'.trans hle, hle.vertexSet_mono hvG', P, u, rfl, ?_, hPdisj, hdist⟩⟩
  intro i
  rcases hP i with ⟨⟨hPle, hw⟩, hne, huH, hinter, hEdisj⟩
  exact ⟨⟨hPle.trans hle, hw⟩, hne, huH, hinter, hEdisj⟩

/-- Soundness for the spider-center case using `Disjoint E(ray u) E(H.graph)` directly. -/
private theorem sound_center_of_disj {α β : Type*} {G : _root_.Graph α β} {H : DrawnWall α β}
    {k l mStar r : ℕ} {H_sub : Fin k → GM13.Wall α β}
    (hHG : H.graph ≤ G) (hl : 3 ≤ l) (hrm : mStar ≤ r)
    (hsub : ∀ i : Fin k, (H_sub i).IsSubwallOf H.toWall)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hdist : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → r ≤ wallSubgraphDist H (H_sub i₁).graph (H_sub i₂).graph)
    {F : PartialSpiderForest G H H_sub k} (hloc : IsLocallyMinimal F)
    {j : Fin F.t} (hlj : l ≤ (F.spiders j).leaves.card)
    {c : α} {ray : α → _root_.Graph α β}
    (hc : c ∈ V((F.spiders j).tree) \ V(H.graph))
    (hray : ∀ u ∈ (F.spiders j).leaves, IsGraphPathWithEnds G (ray u) c u ∧
      V(ray u) ∩ V(H.graph) = {u} ∧ Disjoint E(ray u) E(H.graph))
    (hray_disj : ∀ u₁ ∈ (F.spiders j).leaves, ∀ u₂ ∈ (F.spiders j).leaves, u₁ ≠ u₂ →
      V(ray u₁) ∩ V(ray u₂) = {c}) :
    ∃ S : _root_.Graph α β, IsLMStarOver G H l mStar S c := by
  have h3 : 3 ≤ (F.spiders j).leaves.card := hl.trans hlj
  have hess_all := IsLocallyMinimal.all_leaves_essential_of_three_leaves hsub hdisj hloc h3
  let embL : Fin l ↪ (F.spiders j).leaves :=
    (Fin.castLEEmb hlj).trans (F.spiders j).leaves.equivFin.symm.toEmbedding
  let u : Fin l → α := fun a => (embL a).1
  let P : Fin l → _root_.Graph α β := fun a => ray (u a)
  have hu_mem : ∀ a : Fin l, u a ∈ (F.spiders j).leaves := fun a => (embL a).2
  have hu_inj : Function.Injective u := fun a b hab => embL.injective (Subtype.ext hab)
  refine ⟨subgraphSUnion G (Set.range P),
    ⟨hl, hHG, (F.spiders j).tree_le.1.vertexSet_mono hc.1, P, u, rfl, ?_, ?_, ?_⟩⟩
  · intro a
    obtain ⟨hpath, hinter, hEdisj⟩ := hray (u a) (hu_mem a)
    have hu_H : u a ∈ V(H.graph) := ((F.spiders j).mem_tree_and_wall_of_mem_leaves (hu_mem a)).2
    have hne : u a ≠ c := fun h => hc.2 (h ▸ hu_H)
    refine ⟨hpath, hne, hu_H, ?_, hEdisj⟩
    rw [hinter]; intro x hx; exact Or.inr hx
  · intro a b hab
    exact hray_disj (u a) (hu_mem a) (u b) (hu_mem b) (hu_inj.ne hab)
  · intro a b hab
    obtain ⟨i_a, h_ia⟩ := hess_all (u a) (hu_mem a)
    obtain ⟨i_b, h_ib⟩ := hess_all (u b) (hu_mem b)
    have hi_ne : i_a ≠ i_b := essential_subwall_ne_of_ne F h_ia h_ib (hu_inj.ne hab)
    exact hrm.trans (le_dist_of_le_wallSubgraphDist (hdist i_a i_b hi_ne)
      (F.isEssential_spec h_ia).2.1.1 (F.isEssential_spec h_ib).2.1.1)

/-- Main soundness & completeness theorem for `RawForest`:
Given a valid, locally minimal `RawForest F` covering `k = theorem_9_2_boundK l mStar p`
spaced subwalls of a Fig. 1 wall `H_drawn ≤ G` (in `offWallGraph G we mz`):
1. **Soundness (high-degree spider):** if `j < F.length` and `l ≤ (F[j]'hj).leaves.length`, then
   `v = (F[j]'hj).center` satisfies `v < G.n ∧ v ∉ Z ∧ ∃ S, IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S v`.
2. **Soundness (shared leaf):** if `v` appears in `≥ l` spiders of `F`, then
   `v < G.n ∧ v ∉ Z ∧ ∃ S, IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S v`.
3. **Completeness:** if `G` has no `K_p`-minor (`¬ HasGraphModel (GM16.completeGraph p) (G.toGMGraph hG)`),
   then at least one of (1) or (2) MUST occur! -/
theorem rawForest_sound_and_complete {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} (hfig : H_drawn.IsFigure1)
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    {l mStar p : ℕ} (hl : 3 ≤ l)
    {H_sub : Fin (theorem_9_2_boundK l mStar p) → GM13.Wall ℕ ℕ}
    (hsub : ∀ i, (H_sub i).IsSubwallOf H_drawn.toWall)
    (hdist : ∀ i j, i ≠ j →
      theorem_9_2_boundR l mStar p ≤ wallSubgraphDist H_drawn (H_sub i).graph (H_sub j).graph)
    {F : List RawSpider}
    (hF : RawForestValid (offWallGraph G we mz) V(H_drawn.graph) H_sub (theorem_9_2_boundK l mStar p) F)
    (hloc : RawForestLocalMin H_sub (theorem_9_2_boundK l mStar p) F) :
    (∀ j (hj : j < F.length), l ≤ (F[j]'hj).leaves.length →
      let v := (F[j]'hj).center
      v < G.n ∧ v ∉ Z ∧ ∃ S, IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S v) ∧
    (∀ v : ℕ, l ≤ (List.finRange F.length |>.filter (fun j : Fin F.length => v ∈ (F[j.1]'j.2).leaves)).length →
      v < G.n ∧ v ∉ Z ∧ ∃ S, IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S v) ∧
    (¬ HasGraphModel (GM16.completeGraph p) (G.toGMGraph hG) →
      (∃ (j : ℕ) (hj : j < F.length), l ≤ (F[j]'hj).leaves.length) ∨
      (∃ v : ℕ, l ≤ (List.finRange F.length |>.filter (fun j : Fin F.length => v ∈ (F[j.1]'j.2).leaves)).length)) := by
  let G' := GM09.subgraphUnion (G.toGMGraph hG)
    ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hG'G : G' ≤ G.toGMGraph hG := GM09.subgraphUnion_le hle_ind hHG
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  -- Lift each spider `F[j]` to a `GM13.SpiderTree G' H_drawn`
  have htrees : ∀ j : Fin F.length, ∃ T : SpiderTree G' H_drawn,
      T.leaves = (F[j.1]'j.2).leaves.toFinset ∧
      V(T.tree) = (F[j.1]'j.2).verts ∧
      (∀ v ∈ V(T.tree), v < G.n ∧ v ∉ Z) ∧
      (3 ≤ (F[j.1]'j.2).leaves.length →
        ∃ ray : ℕ → _root_.Graph ℕ ℕ,
          (F[j.1]'j.2).center ∈ V(T.tree) \ V(H_drawn.graph) ∧
          (∀ u ∈ T.leaves, IsGraphPathWithEnds G' (ray u) (F[j.1]'j.2).center u ∧
            V(ray u) ∩ V(H_drawn.graph) = {u} ∧ Disjoint E(ray u) E(H_drawn.graph)) ∧
          (∀ u₁ ∈ T.leaves, ∀ u₂ ∈ T.leaves, u₁ ≠ u₂ → V(ray u₁) ∩ V(ray u₂) = {(F[j.1]'j.2).center})) :=
    fun j => (hF.spiders_valid _ (List.getElem_mem j.2)).toSpiderTree hG hHG hWE hZ
  choose T hTL hTV hTZ hTray using htrees
  let PF : PartialSpiderForest G' H_drawn H_sub (theorem_9_2_boundK l mStar p) := {
    t := F.length
    spiders := T
    inter_subset_wall := fun j₁ j₂ hne v ⟨hv1, hv2⟩ => by
      by_contra hvW
      rw [hTV j₁] at hv1; rw [hTV j₂] at hv2
      exact Set.disjoint_left.mp (hF.pairwise_disj j₁.1 j₂.1 j₁.2 j₂.2 (fun h => hne (Fin.ext h)))
        ⟨hv1, hvW⟩ ⟨hv2, hvW⟩
    covers := fun i hi => by
      obtain ⟨j, hj, v, hv, u, hu, hvin, huout⟩ := hF.covers i hi
      exact ⟨⟨j, hj⟩, v, u, by rw [hTL]; exact List.mem_toFinset.mpr hv,
        by rw [hTL]; exact List.mem_toFinset.mpr hu, hvin, huout⟩
  }
  have hcov_iff : ∀ (j : Fin F.length) (i : Fin (theorem_9_2_boundK l mStar p)),
      PF.SpiderCovers j i ↔ (F[j.1]'j.2).Covers (H_sub i) := by
    intro j i
    simp only [PartialSpiderForest.SpiderCovers, RawSpider.Covers, PF, hTL j, List.mem_toFinset]
  have hcard_eq : ∀ j : Fin F.length, (PF.spiders j).leaves.card = (F[j.1]'j.2).leaves.length := by
    intro j; dsimp [PF]; rw [hTL j, List.toFinset_card_of_nodup (hF.spiders_valid _ (List.getElem_mem j.2)).leaves_nodup]
  have hPF_loc : IsLocallyMinimal PF := by
    refine ⟨fun j₀ hall => hloc.1 j₀.1 j₀.2 (fun i hi => ?_),
      fun j₀ w₀ h3 hw₀ hall => hloc.2 j₀.1 j₀.2 w₀ (by rwa [← hcard_eq j₀])
        (by simpa [PF, hTL j₀] using hw₀) (fun i hi => ?_)⟩
    · obtain ⟨j', hj', hcov⟩ := hall i hi
      exact ⟨j'.1, j'.2, fun h => hj' (Fin.ext h), (hcov_iff j' i).mp hcov⟩
    · rcases hall i hi with ⟨j', hj', hcov⟩ | ⟨v, hv, u, hu, hvin, huout⟩
      · exact Or.inl ⟨j'.1, j'.2, fun h => hj' (Fin.ext h), (hcov_iff j' i).mp hcov⟩
      · simp only [Finset.mem_erase, PF, hTL j₀, List.mem_toFinset] at hv hu
        exact Or.inr ⟨v, hv.2, u, hu.2, hv.1, hu.1, hvin, huout⟩
  have hr_ge_m : mStar ≤ theorem_9_2_boundR l mStar p := le_max_left _ _
  have hr_pos : 0 < theorem_9_2_boundR l mStar p := by
    have h1 : 64 ≤ theorem_9_2_boundR l mStar p :=
      le_trans (by wr_omega) ((le_max_right _ _).trans (le_max_right _ _))
    wr_omega
  have hdisj : Pairwise (fun i₁ i₂ => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)) :=
    fun i₁ i₂ hne => disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist i₁ i₂ hne))
  -- Helper: Finset filter card = List.finRange filter length
  have hfilt_eq : ∀ v : ℕ,
      (Finset.univ.filter (fun j : Fin F.length => v ∈ (PF.spiders j).leaves)).card =
      ((List.finRange F.length).filter (fun j : Fin F.length => v ∈ (F[j.1]'j.2).leaves)).length := by
    intro v
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange F.length).filter _)]
    congr 1; ext j
    simp [PF, hTL j]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Soundness: high-degree spider center
    intro j hj hlj
    have h3 : 3 ≤ (F[j]'hj).leaves.length := hl.trans hlj
    obtain ⟨ray, hc, hray, hray_disj⟩ := hTray ⟨j, hj⟩ h3
    obtain ⟨S', hstar'⟩ := sound_center_of_disj hHG' hl hr_ge_m hsub hdisj hdist hPF_loc
      (j := ⟨j, hj⟩) (by rwa [hcard_eq ⟨j, hj⟩]) hc hray hray_disj
    have hVZ := hTZ ⟨j, hj⟩ _ hc.1
    exact ⟨hVZ.1, hVZ.2, isLMStarOver_mono_graph hG'G hstar'⟩
  · -- (2) Soundness: shared leaf in `≥ l` spiders
    intro v hdeg
    let Tset := Finset.univ.filter (fun j : Fin F.length => v ∈ (PF.spiders j).leaves)
    have hlT : l ≤ Tset.card := by rwa [hfilt_eq v]
    have hpos : 0 < Tset.card := by wr_omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
    have hv_leaf0 : v ∈ (PF.spiders j₀).leaves := (Finset.mem_filter.mp hj₀).2
    have hVZ := hTZ j₀ v ((T j₀).mem_tree_and_wall_of_mem_leaves hv_leaf0).1
    obtain ⟨S', hstar'⟩ := IsLocallyMinimal.sound_leaf hHG' hl hr_ge_m hsub hdisj hdist hPF_loc
      hlT (fun j hj => (Finset.mem_filter.mp hj).2)
    exact ⟨hVZ.1, hVZ.2, isLMStarOver_mono_graph hG'G hstar'⟩
  · -- (3) Completeness: if `G` has no `K_p`-minor, one of (1) or (2) holds!
    intro hnoKp
    have hHG'_wall : IsWallIn G' H_drawn.toWall := hHG'
    rcases IsLocallyMinimal.exists_high_deg_or_Kp hl hfig hHG'_wall hsub hdist hPF_loc with
      (⟨j, hlj⟩ | ⟨v, Tset, hlT, hvT⟩) | hKpG'
    · left; exact ⟨j.1, j.2, by rwa [← hcard_eq j]⟩
    · right
      refine ⟨v, ?_⟩
      rw [← hfilt_eq v]
      have hsubT : Tset ⊆ Finset.univ.filter (fun j : Fin F.length => v ∈ (PF.spiders j).leaves) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvT j hj⟩
      exact hlT.trans (Finset.card_le_card hsubT)
    · exfalso
      exact hnoKp (HasGraphModel.mono hKpG' hG'G)

end MinorDecomp.Wall
