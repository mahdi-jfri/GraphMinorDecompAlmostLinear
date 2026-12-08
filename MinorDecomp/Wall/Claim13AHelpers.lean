module

public import MinorDecomp.Wall.Claim13AMaskAlgo
public import MinorDecomp.Wall.Claim13ASpiderAlgo
public import MinorDecomp.Wall.KKRFlatness
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridges and Mask/Corner Word-RAM Primitives for Claim 13.A

This file provides the shared pure bridges and linear- and constant-time Word-RAM helpers used by the
apex-peeling (`Claim13APeelAlgo.lean`) and flatness-selection (`Claim13AAlgo.lean`) phases of the
linear-time Word-RAM implementation of **Claim 13.A** (`claim:flat-wall`, Section 13):

1. **Pure graph & GM13 bridges:**
   - `offWallGraph_zero_eq_deleteVertsGraph`: passing an all-zero wall-edge mask to `offWallGraph`
     yields `deleteVertsGraph G Z` identically.
   - `escapeBfs_nonDividing_of_some`: converse of `escapeBfs_dividing_of_none` — an escape path in
     `offWallGraph G we mz` certifies `GM13.IsNonDividingSubwall`.
   - `markSet_wallVerts_from_csr` & `markSet_wallEdges_from_csr`: scanning the full horizontal and
     vertical wall CSR arrays produces exact indicators of `W.verts` and `W.edges`.
   - `claim13A_peel_termination`: in a `K_p`-minor-free graph (`2 ≤ p`), at most `p.choose 2 - 1`
     distinct `(l, mStar)`-star centers over `H_drawn` can exist (`GM13.theorem_7_7_explicit`).
   - `claim13A_flat_pigeonhole`: once `|Z| < p.choose 2` and `< theorem_9_3_boundK p` candidate
     subwalls are non-dividing, in a `K_p`-minor-free graph at least `p ^ 2` candidate subwalls are
     simultaneously disjoint from `Z`, dividing in `G'`, and flat in `G - Z`
     (`GM13.theorem_9_1_explicit`).
   - `candSubwallInterior` & `claim13A_interior_shift_sound`: shifting `p ^ 2` flat dividing
     `(2h + 3) × (2h + 3)` candidate subwalls inward by `(2, 2)` yields `p ^ 2` height-`h` subwalls
     satisfying every conclusion of `claim_13_A`.
2. **Word-RAM helpers:**
   - `markSubwallMasks`: zero + horizontal + vertical + `diffMask` wrapper (`O(G.n + G.m + 1)`).
   - `markWallMasks`: fills `M_W` (`W.verts`) and `we` (`W.edges`) from wall CSR (`O(G.n + G.m + 1)`).
   - `masksDisjoint`: tests `Disjoint (markSet M_A) (markSet M_B)` in `O(n)` time.
   - `readSubwallCorners`: reads the 4 corners of a proper `h' × h'` subwall from `wallBranchTable W`
     in `O(1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

/-! ## 1. Pure Graph, Wall CSR, and GM13 Bridges -/

lemma offWallGraph_zero_eq_deleteVertsGraph {G : Graph} (hG : G.IsValid)
    {mz : List ℕ} {Z : Finset ℕ} (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z) :
    offWallGraph G (List.replicate G.m 0) mz = deleteVertsGraph G Z := by
  cases G with | mk n edges =>
  dsimp [offWallGraph, deleteVertsGraph, Graph.m, Graph.edge]
  congr 1
  have haux : ∀ (l : List (ℕ × ℕ)),
      (∀ e ∈ l, e.1 < n ∧ e.2 < n) →
      (List.finRange l.length).filterMap (fun j =>
        let e := l[j.1]'j.2
        if (List.replicate l.length 0).getD j.1 0 = 0 ∧ mz.getD e.1 0 = 0 ∧ mz.getD e.2 0 = 0 then
          some e
        else none) =
      l.filter (fun e => !(decide (e.1 ∈ Z) || decide (e.2 ∈ Z))) := by
    intro l hl
    have hfm : (List.finRange l.length).filterMap (fun j =>
        let e := l[j.1]'j.2
        if (List.replicate l.length 0).getD j.1 0 = 0 ∧ mz.getD e.1 0 = 0 ∧ mz.getD e.2 0 = 0 then
          some e
        else none) =
      (List.finRange l.length).filterMap (fun j =>
        if !(decide ((l[j.1]'j.2).1 ∈ Z) || decide ((l[j.1]'j.2).2 ∈ Z)) then some (l[j.1]'j.2) else none) := by
      congr 1; funext j
      have hj := hl _ (List.getElem_mem j.2)
      have hrep : (List.replicate l.length 0).getD j.1 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_replicate]
      have h1 : mz.getD (l[j.1]'j.2).1 0 = 0 ↔ (l[j.1]'j.2).1 ∉ Z := by
        have := hZ _ hj.1; tauto
      have h2 : mz.getD (l[j.1]'j.2).2 0 = 0 ↔ (l[j.1]'j.2).2 ∉ Z := by
        have := hZ _ hj.2; tauto
      dsimp only
      rw [hrep]
      by_cases hcond : (0 = 0 ∧ mz.getD (l[j.1]'j.2).1 0 = 0 ∧ mz.getD (l[j.1]'j.2).2 0 = 0)
      · have hnotZ : (!(decide ((l[j.1]'j.2).1 ∈ Z) || decide ((l[j.1]'j.2).2 ∈ Z))) = true := by
          simp [h1.mp hcond.2.1, h2.mp hcond.2.2]
        rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
          ite_eq_left_iff.mpr (fun h => (h hnotZ).elim)]
      · have hZmem : ¬ ((!(decide ((l[j.1]'j.2).1 ∈ Z) || decide ((l[j.1]'j.2).2 ∈ Z))) = true) := by
          intro hnotZ
          simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnotZ
          exact hcond ⟨rfl, h1.mpr hnotZ.1, h2.mpr hnotZ.2⟩
        rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim),
          ite_eq_right_iff.mpr (fun h => (hZmem h).elim)]
    have hmap : ∀ (xs : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
        (List.finRange xs.length).filterMap (fun j => if p (xs[j.1]'j.2) then some (xs[j.1]'j.2) else none) =
          xs.filter p := by
      intro xs p
      induction xs with
      | nil => rfl
      | cons a as ih =>
        rw [List.filter_cons]
        have h1 : (List.finRange (a :: as).length).filterMap
              (fun j => if p ((a :: as)[j.1]'j.2) then some ((a :: as)[j.1]'j.2) else none) =
            (if p a then [a] else []) ++
              (List.finRange as.length).filterMap
                (fun j => if p (as[j.1]'j.2) then some (as[j.1]'j.2) else none) := by
          change (List.finRange (as.length + 1)).filterMap
              (fun j : Fin (as.length + 1) => if p ((a :: as)[j.1]'j.2) then some ((a :: as)[j.1]'j.2) else none) = _
          rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
          cases hpa : p a <;> simp [hpa]
        rw [h1, ih]
        cases p a <;> rfl
    exact hfm.trans (hmap l (fun e => !(decide (e.1 ∈ Z) || decide (e.2 ∈ Z))))
  exact haux edges hG

lemma escapeBfs_nonDividing_of_some {G : Graph} (hG : G.IsValid)
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : GM13.Wall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hsub : H_sub.IsSubwallOf H_drawn.toWall)
    (hsub_V : V(H_sub.graph) ⊆ V(H_drawn.graph))
    {we mz : List ℕ} {Z : Set ℕ}
    (hWE : ∀ j < G.m, we.getD j 0 ≠ 0 ↔ j ∈ E(H_drawn.graph))
    (hZ : ∀ v < G.n, mz.getD v 0 ≠ 0 ↔ v ∈ Z)
    {vs : List ℕ}
    (hvs : IsEscapePath (offWallGraph G we mz)
      H_sub.insideVerts (V(H_drawn.graph) \ V(H_sub.graph)) V(H_drawn.graph) vs) :
    GM13.IsNonDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ Z)) H_drawn.graph)
      H_drawn.toWall H_sub := by
  rcases hvs with ⟨hlen, hnd, _hlt, hhead, hlast, hint, hadj⟩
  have hne : vs.reverse ≠ [] := by simp [List.ne_nil_of_length_pos (by wr_omega : 0 < vs.length)]
  have hhead_rev : vs.reverse.headD 0 = vs.getLastD 0 := list_headD_reverse (by wr_omega)
  have hlast_rev : vs.reverse.getLastD 0 = vs.headD 0 := list_getLastD_reverse (by wr_omega)
  obtain ⟨P, hHP, _⟩ := gm13_hPath_of_offWall_path hG hHG hWE hZ hne
    (List.nodup_reverse.mpr hnd) (by simpa using hlen)
    (hhead_rev ▸ hsub_V (H_sub.insideVerts_subset hlast))
    (hlast_rev ▸ hhead.1)
    (fun k hk hk0 hkl => by
      rw [List.length_reverse] at hk hkl
      rw [List.getElem_reverse]
      have hni := (hint (vs.length - 1 - k) (by wr_omega) (by wr_omega)).1
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hni)
    (fun k hk => by
      rw [List.length_reverse] at hk
      rw [List.getElem_reverse, List.getElem_reverse]
      have hhe := hasEdge_symm (hadj (vs.length - 1 - (k + 1)) (by wr_omega))
      have heq : vs.length - 1 - (k + 1) + 1 = vs.length - 1 - k := by wr_omega
      simp only [heq] at hhe
      exact (hasEdge_iff_exists_fin _ _ _).mp hhe)
  exact ⟨hsub, P, vs.reverse.headD 0, vs.reverse.getLastD 0, hHP, hhead_rev ▸ hlast, hlast_rev ▸ hhead⟩

lemma wallHorizVerts_mem_lt {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) :
    ∀ x ∈ wallHorizVerts W e, x < G.n := by
  intro x hx
  unfold wallHorizVerts at hx; dsimp only at hx
  split_ifs at hx with hw hc
  · cases hx
  · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1)
      _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2)
      ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩).1
    exact hV.2.2.2.1 x hx
  · cases hx

lemma wallVertVerts_mem_lt {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) :
    ∀ x ∈ wallVertVerts W e, x < G.n := by
  intro x hx
  unfold wallVertVerts at hx; dsimp only at hx
  split_ifs at hx with hw hc
  · cases hx
  · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1)
      _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2)
      ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
        Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩).1
    exact hV.2.2.2.1 x hx
  · cases hx

lemma wallHorizEdges_mem_lt {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) :
    ∀ x ∈ wallHorizEdges W e, x < G.m := by
  intro x hx
  unfold wallHorizEdges at hx; dsimp only at hx
  split_ifs at hx with hw hc
  · cases hx
  · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1)
      _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2)
      ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩).1
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    exact (hV.2.2.2.2 ⟨t, ht⟩).1
  · cases hx

lemma wallVertEdges_mem_lt {G : Graph} {Q : ℕ} (W : Wall G Q Q) (e : ℕ) :
    ∀ x ∈ wallVertEdges W e, x < G.m := by
  intro x hx
  unfold wallVertEdges at hx; dsimp only at hx
  split_ifs at hx with hw hc
  · cases hx
  · have hV := (W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1)
      _ (gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2)
      ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
        Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩).1
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    exact (hV.2.2.2.2 ⟨t, ht⟩).1
  · cases hx

private lemma elemWallVerts_has_adj {Q : ℕ} (hQ : 2 ≤ Q) {u : ℕ} (hu : u ∈ elemWallVerts Q Q) :
    ∃ v ∈ elemWallVerts Q Q, (elemWallAdj Q Q).Adj u v := by
  obtain ⟨i, j, rfl, hi, hj, hnc⟩ := mem_elemWallVerts_iff.mp hu
  by_cases hj1 : j + 1 < 2 * Q ∧ isElemWallCorner Q Q i (j + 1) = false
  · exact ⟨gridVertex (2 * Q) i (j + 1), gridVertex_mem_elemWallVerts hi hj1.1 hj1.2,
      ⟨i, j, i, j + 1, rfl, rfl, hi, hj, hi, hj1.1, hnc, hj1.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
  · have hj0 : 0 < j ∧ isElemWallCorner Q Q i (j - 1) = false := by
      rw [isElemWallCorner_eq_false_iff] at hnc ⊢
      by_cases hev : Q % 2 = 0
      · simp only [hev, ↓reduceIte] at hnc ⊢
        constructor
        · by_contra h0; have hjz : j = 0 := by wr_omega
          subst hjz; apply hj1; refine ⟨by wr_omega, ?_⟩
          rw [isElemWallCorner_eq_false_iff]; simp only [hev, ↓reduceIte]
          exact ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
        · exact ⟨fun ⟨h1, h2⟩ => by wr_omega, fun ⟨h1, h2⟩ => by wr_omega⟩
      · simp only [hev, ↓reduceIte] at hnc ⊢
        constructor
        · by_contra h0; have hjz : j = 0 := by wr_omega
          subst hjz; apply hj1; refine ⟨by wr_omega, ?_⟩
          rw [isElemWallCorner_eq_false_iff]; simp only [hev, ↓reduceIte]
          exact ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
        · refine ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨h1, h2⟩ => ?_⟩
          apply hj1; refine ⟨by wr_omega, ?_⟩
          rw [isElemWallCorner_eq_false_iff]; simp only [hev, ↓reduceIte]
          exact ⟨fun ⟨_, _⟩ => by wr_omega, fun ⟨_, _⟩ => by wr_omega⟩
    exact ⟨gridVertex (2 * Q) i (j - 1), gridVertex_mem_elemWallVerts hi (by wr_omega) hj0.2,
      ⟨i, j, i, j - 1, rfl, rfl, hi, hj, hi, by wr_omega, hnc, hj0.2, Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩⟩

private lemma vertMap_mem_edgePath_verts' {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {u v : ℕ} (hu : u ∈ elemWallVerts Q Q) (hv : v ∈ elemWallVerts Q Q)
    (hadj : (elemWallAdj Q Q).Adj u v) :
    W.subdiv.vertMap u ∈ (W.subdiv.edgePath s(u, v)).verts := by
  have hV := W.subdiv.edgePath_valid u hu v hv hadj
  have hne := hV.1.1
  have hfm : (W.subdiv.edgePath s(u, v)).first ∈ (W.subdiv.edgePath s(u, v)).verts := by
    cases h : (W.subdiv.edgePath s(u, v)).verts with
    | nil => exact (hne h).elim
    | cons a as => simp [Path.first, h]
  have hlm : (W.subdiv.edgePath s(u, v)).last ∈ (W.subdiv.edgePath s(u, v)).verts := by
    have h1 := List.getLast_mem hne
    have h2 : (W.subdiv.edgePath s(u, v)).verts.getLast hne = (W.subdiv.edgePath s(u, v)).last := by
      unfold Path.last; rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
    rwa [← h2]
  rcases hV.2 with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1 ▸ hfm
  · exact h2 ▸ hlm

private lemma wallHorizVerts_eq_path {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i < Q) (hj : j + 1 < 2 * Q)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q i (j + 1) = false) :
    wallHorizVerts W (i * (2 * Q - 1) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))).verts := by
  have hwpos : 0 < 2 * Q - 1 := by wr_omega
  have hdiv : (i * (2 * Q - 1) + j) / (2 * Q - 1) = i := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt (by wr_omega), Nat.zero_add]
  have hmod : (i * (2 * Q - 1) + j) % (2 * Q - 1) = j := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
  unfold wallHorizVerts
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hc1, hc2, and_self]

private lemma wallVertVerts_eq_path {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i + 1 < Q) (hj : j < 2 * Q) (hpar : i % 2 = j % 2)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q (i + 1) j = false) :
    wallVertVerts W (i * (2 * Q) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)).verts := by
  have hwpos : 0 < 2 * Q := by wr_omega
  have hdiv : (i * (2 * Q) + j) / (2 * Q) = i := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (2 * Q) + j) % (2 * Q) = j := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold wallVertVerts
  simp only [show 2 * Q ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hpar, hc1, hc2, and_self]

private lemma wallHorizEdges_eq_path {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i < Q) (hj : j + 1 < 2 * Q)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q i (j + 1) = false) :
    wallHorizEdges W (i * (2 * Q - 1) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) i (j + 1))).edges := by
  have hwpos : 0 < 2 * Q - 1 := by wr_omega
  have hdiv : (i * (2 * Q - 1) + j) / (2 * Q - 1) = i := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt (by wr_omega), Nat.zero_add]
  have hmod : (i * (2 * Q - 1) + j) % (2 * Q - 1) = j := by
    rw [show i * (2 * Q - 1) + j = j + (2 * Q - 1) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by wr_omega)]
  unfold wallHorizEdges
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hc1, hc2, and_self]

private lemma wallVertEdges_eq_path {G : Graph} {Q : ℕ} (W : Wall G Q Q)
    {i j : ℕ} (hi : i + 1 < Q) (hj : j < 2 * Q) (hpar : i % 2 = j % 2)
    (hc1 : isElemWallCorner Q Q i j = false) (hc2 : isElemWallCorner Q Q (i + 1) j = false) :
    wallVertEdges W (i * (2 * Q) + j) =
      (W.subdiv.edgePath s(gridVertex (2 * Q) i j, gridVertex (2 * Q) (i + 1) j)).edges := by
  have hwpos : 0 < 2 * Q := by wr_omega
  have hdiv : (i * (2 * Q) + j) / (2 * Q) = i := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_div_left _ _ hwpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i * (2 * Q) + j) % (2 * Q) = j := by
    rw [show i * (2 * Q) + j = j + (2 * Q) * i by rw [Nat.add_comm]; congr 1; exact Nat.mul_comm _ _,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold wallVertEdges
  simp only [show 2 * Q ≠ 0 by wr_omega, ↓reduceIte, hdiv, hmod, hi, hj, hpar, hc1, hc2, and_self]

theorem markSet_wallVerts_from_csr {G : Graph} {Q : ℕ} (hQ : 2 ≤ Q) (W : Wall G Q Q) :
    let Kh := Q * (2 * Q - 1)
    let Kv := (Q - 1) * (2 * Q)
    let m1 := markSlicePrefix (targets Kh (wallHorizVerts W)) (List.replicate G.n 0) 0
      (start (wallHorizVerts W) Kh)
    let m2 := markSlicePrefix (targets Kv (wallVertVerts W)) m1 0
      (start (wallVertVerts W) Kv)
    m2.length = G.n ∧ markSet m2 = W.verts := by
  intro Kh Kv m1 m2
  have hlen1 : m1.length = G.n := by simp [m1, length_markSlicePrefix]
  have hlen2 : m2.length = G.n := by simp [m2, length_markSlicePrefix, hlen1]
  refine ⟨hlen2, ?_⟩
  ext x
  simp only [markSet, Set.mem_ofPred_eq, hlen2]
  have hzero : ∀ y < G.n, (List.replicate G.n 0).getD y 0 = 0 := fun y hy => by
    rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_replicate]
  constructor
  · rintro ⟨hx, hne⟩
    dsimp only [m2, m1] at hne
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [hlen1]; exact hx),
      markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by simp [hx])] at hne
    rcases hne with (h0 | ⟨t, ht, hget⟩) | ⟨t, ht, hget⟩
    · exact (h0 (hzero x hx)).elim
    · have hmem := (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mp
        ⟨t, by change t < start (wallHorizVerts W) Kh - 0; wr_omega,
            by change (targets Kh (wallHorizVerts W)).getD (0 + t) 0 = x; exact hget⟩
      rcases hmem with ⟨e, _, _, he⟩
      unfold wallHorizVerts at he; dsimp only at he
      split_ifs at he with hw hc
      · cases he
      · exact Or.inr ⟨_, gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1,
          _, gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2,
          ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩, he⟩
      · cases he
    · have hmem := (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mp
        ⟨t, by change t < start (wallVertVerts W) Kv - 0; wr_omega,
            by change (targets Kv (wallVertVerts W)).getD (0 + t) 0 = x; exact hget⟩
      rcases hmem with ⟨e, _, _, he⟩
      unfold wallVertVerts at he; dsimp only at he
      split_ifs at he with hw hc
      · cases he
      · exact Or.inr ⟨_, gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1,
          _, gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2,
          ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩, he⟩
      · cases he
  · intro hxW
    have hex_edge : ∃ u ∈ elemWallVerts Q Q, ∃ v ∈ elemWallVerts Q Q,
        (elemWallAdj Q Q).Adj u v ∧ x ∈ (W.subdiv.edgePath s(u, v)).verts := by
      rcases hxW with ⟨u, hu, rfl⟩ | h
      · obtain ⟨v, hv, hadj⟩ := elemWallVerts_has_adj hQ hu
        exact ⟨u, hu, v, hv, hadj, vertMap_mem_edgePath_verts' W hu hv hadj⟩
      · exact h
    rcases hex_edge with ⟨u, hu, v, hv, hadj, hxP⟩
    have hxlt : x < G.n := (W.subdiv.edgePath_valid u hu v hv hadj).1.2.2.2.1 x hxP
    refine ⟨hxlt, ?_⟩
    dsimp only [m2, m1]
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [hlen1]; exact hxlt),
      markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by simp [hxlt])]
    rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
    rcases hdir with ⟨rfl, hjj | hjj⟩ | ⟨rfl, ⟨hii, hpar⟩ | ⟨hii, hpar⟩⟩
    · left; right
      have hidx : i₁ * (2 * Q - 1) + j₁ < Kh := by
        have h1 : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q - 1) = i₁ * (2 * Q - 1) + (2 * Q - 1) := by ring
        dsimp [Kh]; wr_omega
      have hmem : x ∈ wallHorizVerts W (i₁ * (2 * Q - 1) + j₁) := by
        rw [wallHorizVerts_eq_path W hi₁ (by wr_omega) hc₁ (by rwa [hjj])]
        simpa [hjj] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q - 1) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallHorizVerts W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · left; right
      have hidx : i₁ * (2 * Q - 1) + j₂ < Kh := by
        have h1 : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q - 1) = i₁ * (2 * Q - 1) + (2 * Q - 1) := by ring
        dsimp [Kh]; wr_omega
      have hmem : x ∈ wallHorizVerts W (i₁ * (2 * Q - 1) + j₂) := by
        rw [wallHorizVerts_eq_path W hi₁ (by wr_omega) hc₂ (by rwa [hjj])]
        rw [Sym2.eq_swap]; simpa [hjj] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q - 1) + j₂, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallHorizVerts W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · right
      have hidx : i₁ * (2 * Q) + j₁ < Kv := by
        have h1 : (i₁ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q) = i₁ * (2 * Q) + 2 * Q := by ring
        dsimp [Kv]; wr_omega
      have hmem : x ∈ wallVertVerts W (i₁ * (2 * Q) + j₁) := by
        rw [wallVertVerts_eq_path W (by wr_omega) hj₁ hpar hc₁ (by rwa [hii])]
        simpa [hii] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallVertVerts W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · right
      have hidx : i₂ * (2 * Q) + j₁ < Kv := by
        have h1 : (i₂ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₂ + 1) * (2 * Q) = i₂ * (2 * Q) + 2 * Q := by ring
        dsimp [Kv]; wr_omega
      have hmem : x ∈ wallVertVerts W (i₂ * (2 * Q) + j₁) := by
        rw [wallVertVerts_eq_path W (by wr_omega) hj₁ hpar hc₂ (by rwa [hii])]
        rw [Sym2.eq_swap]; simpa [hii] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₂ * (2 * Q) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallVertVerts W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩

theorem markSet_wallEdges_from_csr {G : Graph} {Q : ℕ} (hQ : 2 ≤ Q) (W : Wall G Q Q) :
    let Kh := Q * (2 * Q - 1)
    let Kv := (Q - 1) * (2 * Q)
    let e1 := markSlicePrefix (targets Kh (wallHorizEdges W)) (List.replicate G.m 0) 0
      (start (wallHorizEdges W) Kh)
    let e2 := markSlicePrefix (targets Kv (wallVertEdges W)) e1 0
      (start (wallVertEdges W) Kv)
    e2.length = G.m ∧ markSet e2 = W.edges := by
  intro Kh Kv e1 e2
  have hlen1 : e1.length = G.m := by simp [e1, length_markSlicePrefix]
  have hlen2 : e2.length = G.m := by simp [e2, length_markSlicePrefix, hlen1]
  refine ⟨hlen2, ?_⟩
  ext x
  simp only [markSet, Set.mem_ofPred_eq, hlen2]
  have hzero : ∀ y < G.m, (List.replicate G.m 0).getD y 0 = 0 := fun y hy => by
    rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_replicate]
  constructor
  · rintro ⟨hx, hne⟩
    dsimp only [e2, e1] at hne
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [hlen1]; exact hx),
      markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by simp [hx])] at hne
    rcases hne with (h0 | ⟨t, ht, hget⟩) | ⟨t, ht, hget⟩
    · exact (h0 (hzero x hx)).elim
    · have hmem := (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mp
        ⟨t, by change t < start (wallHorizEdges W) Kh - 0; wr_omega,
            by change (targets Kh (wallHorizEdges W)).getD (0 + t) 0 = x; exact hget⟩
      rcases hmem with ⟨e, _, _, he⟩
      unfold wallHorizEdges at he; dsimp only at he
      split_ifs at he with hw hc
      · cases he
      · exact ⟨_, gridVertex_mem_elemWallVerts hc.1 (by wr_omega) hc.2.2.1,
          _, gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2,
          ⟨_, _, _, _, rfl, rfl, hc.1, by wr_omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Or.inl ⟨rfl, Or.inl rfl⟩⟩, he⟩
      · cases he
    · have hmem := (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mp
        ⟨t, by change t < start (wallVertEdges W) Kv - 0; wr_omega,
            by change (targets Kv (wallVertEdges W)).getD (0 + t) 0 = x; exact hget⟩
      rcases hmem with ⟨e, _, _, he⟩
      unfold wallVertEdges at he; dsimp only at he
      split_ifs at he with hw hc
      · cases he
      · exact ⟨_, gridVertex_mem_elemWallVerts (by wr_omega) hc.2.1 hc.2.2.2.1,
          _, gridVertex_mem_elemWallVerts hc.1 hc.2.1 hc.2.2.2.2,
          ⟨_, _, _, _, rfl, rfl, by wr_omega, hc.2.1, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2,
            Or.inr ⟨rfl, Or.inl ⟨rfl, hc.2.2.1⟩⟩⟩, he⟩
      · cases he
  · rintro ⟨u, hu, v, hv, hadj, hxP⟩
    have hxlt : x < G.m := by
      rcases List.mem_iff_getElem.mp hxP with ⟨t, ht, rfl⟩
      exact ((W.subdiv.edgePath_valid u hu v hv hadj).1.2.2.2.2 ⟨t, ht⟩).1
    refine ⟨hxlt, ?_⟩
    dsimp only [e2, e1]
    rw [markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by rw [hlen1]; exact hxlt),
      markSlicePrefix_getD_ne_zero_iff _ _ _ _ _ (by simp [hxlt])]
    rcases hadj with ⟨i₁, j₁, i₂, j₂, rfl, rfl, hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩
    rcases hdir with ⟨rfl, hjj | hjj⟩ | ⟨rfl, ⟨hii, hpar⟩ | ⟨hii, hpar⟩⟩
    · left; right
      have hidx : i₁ * (2 * Q - 1) + j₁ < Kh := by
        have h1 : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q - 1) = i₁ * (2 * Q - 1) + (2 * Q - 1) := by ring
        dsimp [Kh]; wr_omega
      have hmem : x ∈ wallHorizEdges W (i₁ * (2 * Q - 1) + j₁) := by
        rw [wallHorizEdges_eq_path W hi₁ (by wr_omega) hc₁ (by rwa [hjj])]
        simpa [hjj] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q - 1) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallHorizEdges W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · left; right
      have hidx : i₁ * (2 * Q - 1) + j₂ < Kh := by
        have h1 : (i₁ + 1) * (2 * Q - 1) ≤ Q * (2 * Q - 1) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q - 1) = i₁ * (2 * Q - 1) + (2 * Q - 1) := by ring
        dsimp [Kh]; wr_omega
      have hmem : x ∈ wallHorizEdges W (i₁ * (2 * Q - 1) + j₂) := by
        rw [wallHorizEdges_eq_path W hi₁ (by wr_omega) hc₂ (by rwa [hjj])]
        rw [Sym2.eq_swap]; simpa [hjj] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kh) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q - 1) + j₂, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallHorizEdges W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · right
      have hidx : i₁ * (2 * Q) + j₁ < Kv := by
        have h1 : (i₁ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₁ + 1) * (2 * Q) = i₁ * (2 * Q) + 2 * Q := by ring
        dsimp [Kv]; wr_omega
      have hmem : x ∈ wallVertEdges W (i₁ * (2 * Q) + j₁) := by
        rw [wallVertEdges_eq_path W (by wr_omega) hj₁ hpar hc₁ (by rwa [hii])]
        simpa [hii] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₁ * (2 * Q) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallVertEdges W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩
    · right
      have hidx : i₂ * (2 * Q) + j₁ < Kv := by
        have h1 : (i₂ + 1) * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
        have h2 : (i₂ + 1) * (2 * Q) = i₂ * (2 * Q) + 2 * Q := by ring
        dsimp [Kv]; wr_omega
      have hmem : x ∈ wallVertEdges W (i₂ * (2 * Q) + j₁) := by
        rw [wallVertEdges_eq_path W (by wr_omega) hj₁ hpar hc₂ (by rwa [hii])]
        rw [Sym2.eq_swap]; simpa [hii] using hxP
      rcases (targets_slice_getD_mem (lo := 0) (hi := Kv) (Nat.zero_le _) le_rfl x).mpr
          ⟨i₂ * (2 * Q) + j₁, Nat.zero_le _, hidx, hmem⟩ with ⟨t, ht, hget⟩
      have hst0 : start (wallVertEdges W) 0 = 0 := rfl
      rw [hst0, Nat.sub_zero] at ht; rw [hst0] at hget
      exact ⟨t, ht, hget⟩

/-- **Apex-peeling termination (`[RS95, (7.7)]`):** in a `K_p`-minor-free graph (`2 ≤ p`), no
`p.choose 2` distinct vertices can each be the center of an `(l, mStar)`-star over `H_drawn`. -/
theorem claim13A_peel_termination {G : Graph} (hG : G.IsValid) {p : ℕ} (hp : 2 ≤ p)
    (hnoKp : ¬ (Wall.completeGraph p).HasMinor G)
    {H_drawn : GM13.DrawnWall ℕ ℕ} (hfig : H_drawn.IsFigure1)
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (v : Fin (p.choose 2) → ℕ) (hv_inj : Function.Injective v)
    (hstar : ∀ i : Fin (p.choose 2),
      ∃ S, GM13.IsLMStarOver (G.toGMGraph hG) H_drawn
        (GM13.theorem_7_7_boundL p) (GM13.theorem_7_7_boundM p) S (v i)) :
    False := by
  choose S hS using hstar
  have hModel := (GM13.theorem_7_7_explicit p hp).2 (G.toGMGraph hG) H_drawn hfig hHG S v hS hv_inj
  exact hnoKp (hasMinor_completeGraph_of_gm13 hG hModel)

/-- Helper: lift a `MinorDecomp.Path` in the compass of `(candSubwall W a).toDeleteVerts` in
`deleteVertsGraph G Z` to a `GM09.IsGraphPathWithEnds` in `GM13.wallCompass G' (H_sub a)`. -/
private lemma lift_compass_path_to_gm13 {G : Graph} (hG : G.IsValid) {p h : ℕ}
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hsub : ∀ a, GM13.IsProperSubwallOf (H_sub a) H_drawn.toWall)
    (hmatch : ∀ a,
      (candSubwall W a).verts = V((H_sub a).graph) ∧
      (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
      (candSubwall W a).insideVerts = (H_sub a).insideVerts)
    {Z : Finset ℕ} {a : Fin (claim13AT p)}
    (hdisjZ : Disjoint (candSubwall W a).verts (Z : Set ℕ)) :
    let G' := GM09.subgraphUnion (G.toGMGraph hG)
      ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph
    let W_del := (candSubwall W a).toDeleteVerts hdisjZ
    W_del.compassVerts ⊆ GM13.wallCompassVerts G' (H_sub a) ∧
    ∀ P : Path,
      P.IsPathIn (deleteVertsGraph G Z) W_del.compassVerts {e | e < (deleteVertsGraph G Z).m} →
      P.first ≠ P.last →
      ∃ P_gm : _root_.Graph ℕ ℕ,
        GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_sub a)) P_gm P.first P.last ∧
        V(P_gm) = {v | v ∈ P.verts} := by
  intro G' W_del
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ)) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  have hQ'2 : 2 ≤ 2 * h + 3 := by wr_omega
  have hper_eq : W_del.perimeterVerts = V((H_sub a).perimeter) :=
    ((candSubwall W a).toDeleteVerts_perimeterVerts hdisjZ hQ'2 hQ'2).trans (hmatch a).2.1
  have hin_eq : W_del.insideVerts = (H_sub a).insideVerts := by
    unfold Wall.insideVerts
    rw [(candSubwall W a).toDeleteVerts_verts hdisjZ,
      (candSubwall W a).toDeleteVerts_perimeterVerts hdisjZ hQ'2 hQ'2]
    exact (hmatch a).2.2
  have hcomp_sub : W_del.compassVerts ⊆ GM13.wallCompassVerts G' (H_sub a) := by
    intro v hv
    rcases hv with hvP | ⟨_, _, u, hu_in, hreach⟩
    · exact Or.inl (hper_eq ▸ hvP)
    · have hstep_del : ∀ {x y : ℕ}, Wall.OffPerAdj (deleteVertsGraph G Z) W_del x y →
          ∃ e, (GM09.deleteVertices G' V((H_sub a).perimeter)).IsLink e x y := by
        intro x y ⟨_, _, hxP, hyP, hadj⟩
        rcases hadj with ⟨_, e, he, hjoin⟩
        have he' : e ∈ G.edges ∧ e.1 ∉ Z ∧ e.2 ∉ Z := by
          simpa only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
            decide_eq_false_iff_not] using he
        rcases List.mem_iff_getElem.mp he'.1 with ⟨j, hj, hgj⟩
        have hxZ : x ∉ (Z : Set ℕ) := by
          rcases hjoin with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact he'.2.1
          · exact he'.2.2
        have hyZ : y ∉ (Z : Set ℕ) := by
          rcases hjoin with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact he'.2.2
          · exact he'.2.1
        have hlink_G : (G.toGMGraph hG).IsLink j x y := ⟨hj, by change Joins (G.edges[j]'hj) x y; rwa [hgj]⟩
        have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))).IsLink j x y := by
          rw [_root_.Graph.induce_isLink]
          exact ⟨hlink_G, ⟨hlink_G.left_mem, hxZ⟩, ⟨hlink_G.right_mem, hyZ⟩⟩
        have hlink_G' : G'.IsLink j x y := hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hHG)
        exact ⟨j, (GM09.deleteVertices_isLink G' V((H_sub a).perimeter)).mpr
          ⟨hlink_G', by rwa [← hper_eq], by rwa [← hper_eq]⟩⟩
      have hwalk : ∀ {x y : ℕ}, Relation.ReflTransGen (Wall.OffPerAdj (deleteVertsGraph G Z) W_del) x y →
          x ∈ V(GM09.deleteVertices G' V((H_sub a).perimeter)) →
          Nonempty (GraphMinor.Surface.GraphWalk (GM09.deleteVertices G' V((H_sub a).perimeter)) x y) := by
        intro x y hr hx
        induction hr with
        | refl => exact ⟨GraphMinor.Surface.GraphWalk.nil hx⟩
        | tail _ hstep ih =>
          obtain ⟨w⟩ := ih
          obtain ⟨e, hl⟩ := hstep_del hstep
          exact ⟨w.append (GraphMinor.Surface.GraphWalk.cons hl (GraphMinor.Surface.GraphWalk.nil hl.right_mem))⟩
      have hu_gm : u ∈ (H_sub a).insideVerts := by rwa [← hin_eq]
      have hu_V : u ∈ V(GM09.deleteVertices G' V((H_sub a).perimeter)) := by
        rw [GM09.vertexSet_deleteVertices]
        exact ⟨((hsub a).graph_le.trans hHG').vertexSet_mono ((H_sub a).insideVerts_subset hu_gm), hu_gm.2⟩
      obtain ⟨w⟩ := hwalk hreach hu_V
      have hv_del := w.mem_vertexSet_of_mem_support w.end_mem_support
      rw [GM09.vertexSet_deleteVertices] at hv_del
      exact Or.inr ⟨hv_del, u, hu_gm, ⟨w⟩⟩
  refine ⟨hcomp_sub, fun P hP _ => ?_⟩
  have hP_lt : ∀ v ∈ P.verts, v < G.n := fun v hv =>
    W_del.compassVerts_lt hQ'2 hQ'2 (hP.2.2.2.1 v hv)
  have h_ex : ∀ i : Fin P.edges.length,
      ∃ j : Fin G.m, G.edge j = (deleteVertsGraph G Z).edge ⟨P.edges[i.1]'i.2, (hP.2.2.2.2 i).1⟩ ∧
        (G.edge j).1 ∉ Z ∧ (G.edge j).2 ∉ Z := by
    intro i
    have hm := (hP.2.2.2.2 i).1
    have hmem : (deleteVertsGraph G Z).edge ⟨P.edges[i.1]'i.2, hm⟩ ∈ (deleteVertsGraph G Z).edges :=
      List.getElem_mem hm
    simp only [deleteVertsGraph, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hmem
    rcases List.mem_iff_getElem.mp hmem.1 with ⟨j, hj, hgj⟩
    exact ⟨⟨j, hj⟩, hgj, by change G.edges[j].1 ∉ Z; rw [hgj]; exact hmem.2.1,
      by change G.edges[j].2 ∉ Z; rw [hgj]; exact hmem.2.2⟩
  let Qp : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (h_ex i).choose.1⟩
  have hQp : Qp.IsPathIn G {v | v < G.n} {e | e < G.m} := by
    refine ⟨hP.1, hP.2.1, by simp [Qp, hP.2.2.1], hP_lt, ?_⟩
    intro ⟨i, hi⟩
    have hi' : i < P.edges.length := by simpa [Qp] using hi
    have hspec := (h_ex ⟨i, hi'⟩).choose_spec
    have hget : Qp.edges[i]'hi = (h_ex ⟨i, hi'⟩).choose.1 := by simp [Qp, List.getElem_ofFn]
    have hlt := (h_ex ⟨i, hi'⟩).choose.2
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hed : G.edge ⟨Qp.edges[i]'hi, hget ▸ hlt⟩ = G.edge (h_ex ⟨i, hi'⟩).choose := by
      congr 1; exact Fin.ext hget
    change Joins (G.edge ⟨Qp.edges[i]'hi, hget ▸ hlt⟩) (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
    rw [hed, hspec.1]; exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2
  let P_gm := Qp.toGMSubgraph G hG hQp
  have hPgm_G := Path.toGMSubgraph_isGraphPathWithEnds hG hQp
  have hPgm_V : V(P_gm) = {v | v ∈ P.verts} := Path.vertexSet_toGMSubgraph hG hQp
  have hPgm_le_K : P_gm ≤ GM13.wallCompass G' (H_sub a) := by
    refine ⟨fun v hv => hcomp_sub (hP.2.2.2.1 v (by rw [hPgm_V] at hv; exact hv)), fun e x y hlink => ?_⟩
    dsimp [GM13.wallCompass]
    rw [_root_.Graph.induce_isLink]
    have hlink_G : (G.toGMGraph hG).IsLink e x y := hlink.mono hPgm_G.1
    have he_mem : e ∈ Qp.edges := by
      have := hlink.edge_mem; rwa [Path.edgeSet_toGMSubgraph hG hQp] at this
    rcases List.mem_ofFn.mp he_mem with ⟨i, rfl⟩
    have hspec := (h_ex i).choose_spec
    have hnotZ : x ∉ (Z : Set ℕ) ∧ y ∉ (Z : Set ℕ) := by
      rcases hlink_G with ⟨hm, hj⟩
      have hed : G.edge ⟨(h_ex i).choose.1, hm⟩ = G.edge (h_ex i).choose := rfl
      rw [hed] at hj
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hspec.2.1, hspec.2.2⟩
      · exact ⟨hspec.2.2, hspec.2.1⟩
    have hlink_ind : ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))).IsLink
        ((h_ex i).choose.1) x y := by
      rw [_root_.Graph.induce_isLink]
      exact ⟨hlink_G, ⟨hlink_G.left_mem, hnotZ.1⟩, ⟨hlink_G.right_mem, hnotZ.2⟩⟩
    have hlink_G' : G'.IsLink ((h_ex i).choose.1) x y :=
      hlink_ind.mono (GM09.le_subgraphUnion_left hle_ind hHG)
    exact ⟨hlink_G', hcomp_sub (hP.2.2.2.1 x (by have hx := hlink.left_mem; rw [hPgm_V] at hx; exact hx)),
      hcomp_sub (hP.2.2.2.1 y (by have hy := hlink.right_mem; rw [hPgm_V] at hy; exact hy))⟩
  exact ⟨P_gm, ⟨hPgm_le_K, hPgm_G.2⟩, hPgm_V⟩

open Classical in
/-- **Flatness pigeonhole (`[RS95, (9.1)]`):** once `|Z| < p.choose 2` and `< theorem_9_3_boundK p`
candidate subwalls are non-dividing in `G' = (G \ Z) ∪ H_drawn`, in a `K_p`-minor-free graph `G`
at least `p ^ 2` candidate subwalls are simultaneously disjoint from `Z`, dividing in `G'`, and
flat in `G - Z`. -/
theorem claim13A_flat_pigeonhole {G : Graph} (hG : G.IsValid) {p h : ℕ}
    (hnoKp : ¬ (Wall.completeGraph p).HasMinor G)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ}
    (hfig : H_drawn.IsFigure1)
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hsub : ∀ a, GM13.IsProperSubwallOf (H_sub a) H_drawn.toWall)
    (hdist : ∀ a b, a ≠ b → claim13AR p ≤ GM13.wallSubgraphDist H_drawn (H_sub a).graph (H_sub b).graph)
    (hmatch : ∀ a,
      (candSubwall W a).verts = V((H_sub a).graph) ∧
      (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
      (candSubwall W a).insideVerts = (H_sub a).insideVerts ∧
      (candSubwall W a).corner 0 = (H_sub a).corner 3 ∧
      (candSubwall W a).corner 1 = (H_sub a).corner 0 ∧
      (candSubwall W a).corner 2 = (H_sub a).corner 1 ∧
      (candSubwall W a).corner 3 = (H_sub a).corner 2)
    {Z : Finset ℕ} (hZ_card : Z.card < p.choose 2)
    (hndiv_lt : (Finset.univ.filter fun a : Fin (claim13AT p) =>
      GM13.IsNonDividingSubwall
        (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph)
        H_drawn.toWall (H_sub a)).card < GM13.theorem_9_3_boundK p) :
    let G' := GM09.subgraphUnion (G.toGMGraph hG)
      ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph
    p ^ 2 ≤ (Finset.univ.filter fun a : Fin (claim13AT p) =>
      GM13.IsDividingSubwall G' H_drawn.toWall (H_sub a) ∧
      ∃ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ),
        ((candSubwall W a).toDeleteVerts hdz).IsFlat).card := by
  intro G'
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ)) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hG'G : G' ≤ G.toGMGraph hG := GM09.subgraphUnion_le hle_ind hHG
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  have hr_pos : 0 < claim13AR p := by unfold claim13AR; wr_omega
  have hdisj_H : Pairwise (fun a b : Fin (claim13AT p) => Disjoint V((H_sub a).graph) V((H_sub b).graph)) :=
    fun a b hab => GM13.disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist a b hab))
  let A_hitZ := Finset.univ.filter fun a : Fin (claim13AT p) => ¬ Disjoint (candSubwall W a).verts (Z : Set ℕ)
  let A_ndiv := Finset.univ.filter fun a : Fin (claim13AT p) => GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub a)
  let A_cross := Finset.univ.filter fun a : Fin (claim13AT p) =>
    GM13.IsDividingSubwall G' H_drawn.toWall (H_sub a) ∧
    ∃ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ), ¬ ((candSubwall W a).toDeleteVerts hdz).IsFlat
  let A_good := Finset.univ.filter fun a : Fin (claim13AT p) =>
    GM13.IsDividingSubwall G' H_drawn.toWall (H_sub a) ∧
    ∃ hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ), ((candSubwall W a).toDeleteVerts hdz).IsFlat
  -- 1. `A_hitZ.card ≤ Z.card < p.choose 2`
  have hhitZ_le : A_hitZ.card ≤ Z.card := by
    have hex : ∀ a : A_hitZ, ∃ z : Z, z.1 ∈ (candSubwall W a.1).verts := by
      intro ⟨a, ha⟩
      have hnd := (Finset.mem_filter.mp ha).2
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzW, hzZ⟩
      exact ⟨⟨z, hzZ⟩, hzW⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro a₁ a₂ heq
      by_contra hne
      have h1 : (f a₁).1 ∈ V((H_sub a₁.1).graph) := (hmatch a₁.1).1 ▸ hf a₁
      have h2 : (f a₁).1 ∈ V((H_sub a₂.1).graph) := (hmatch a₂.1).1 ▸ (heq ▸ hf a₂)
      exact Set.disjoint_left.mp (hdisj_H (fun h => hne (Subtype.ext h))) h1 h2
    simpa using Fintype.card_le_of_injective f hinj
  -- 2. `A_cross.card < theorem_9_1_boundK p` via `GM13.theorem_9_1_explicit p`
  have hcross_lt : A_cross.card < GM13.theorem_9_1_boundK p := by
    by_contra hge
    have hk_le : GM13.theorem_9_1_boundK p ≤ A_cross.card := by wr_omega
    let emb : Fin (GM13.theorem_9_1_boundK p) ↪ A_cross :=
      (Fin.castLEEmb hk_le).trans A_cross.equivFin.symm.toEmbedding
    let idx : Fin (GM13.theorem_9_1_boundK p) → Fin (claim13AT p) := fun i => (emb i).1
    have hidx_inj : Function.Injective idx := fun i j h => emb.injective (Subtype.ext h)
    have hGdel_val : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
    have hQ'2 : 2 ≤ 2 * h + 3 := by wr_omega
    have hcross_ex : ∀ i : Fin (GM13.theorem_9_1_boundK p),
        ∃ P Q : _root_.Graph ℕ ℕ,
          GM13.IsCrossOverWall G' (H_sub (idx i)) P Q ∧
          (V(P) ∪ V(Q)) ⊆ GM13.wallCompassVerts G' (H_sub (idx i)) := by
      intro i
      obtain ⟨hdiv_i, hdz_i, hnflat_i⟩ := (Finset.mem_filter.mp (emb i).2).2
      wr_set W_del := (candSubwall W (idx i)).toDeleteVerts hdz_i
      rw [W_del.isFlat_iff_no_cross hGdel_val hQ'2 hQ'2] at hnflat_i
      push Not at hnflat_i
      rcases hnflat_i with ⟨P₁, P₂, hP₁, hP₂, hdisjP, hend₁, hend₂⟩
      have hcor_eq : ∀ k : Fin 4, W_del.corner k = (candSubwall W (idx i)).corner k :=
        fun k => (candSubwall W (idx i)).toDeleteVerts_corner hdz_i k
      have hcor_inj := W_del.corner_injective hQ'2 hQ'2
      have hfl₁ : P₁.first ≠ P₁.last := by
        rcases hend₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; exact hcor_inj.ne (by decide))
      have hfl₂ : P₂.first ≠ P₂.last := by
        rcases hend₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; exact hcor_inj.ne (by decide))
      have hmatch3 : ∀ a, (candSubwall W a).verts = V((H_sub a).graph) ∧
          (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
          (candSubwall W a).insideVerts = (H_sub a).insideVerts := fun a =>
        ⟨(hmatch a).1, (hmatch a).2.1, (hmatch a).2.2.1⟩
      obtain ⟨hcomp_sub, hlift⟩ := lift_compass_path_to_gm13 hG W hHG hsub hmatch3 hdz_i
      obtain ⟨P₁_gm, hP₁_gm, hV₁_gm⟩ := hlift P₁ hP₁ hfl₁
      obtain ⟨P₂_gm, hP₂_gm, hV₂_gm⟩ := hlift P₂ hP₂ hfl₂
      have hP2_ends : GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_sub (idx i))) P₂_gm
          ((H_sub (idx i)).corner 0) ((H_sub (idx i)).corner 2) := by
        rcases hend₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hcor_eq 1, hcor_eq 3, (hmatch (idx i)).2.2.2.2.1,
            (hmatch (idx i)).2.2.2.2.2.2] at hP₂_gm; exact hP₂_gm
        · rw [h1, h2, hcor_eq 3, hcor_eq 1, (hmatch (idx i)).2.2.2.2.2.2,
            (hmatch (idx i)).2.2.2.2.1] at hP₂_gm; exact hP₂_gm.symm
      have hP1_ends : GM09.IsGraphPathWithEnds (GM13.wallCompass G' (H_sub (idx i))) P₁_gm
          ((H_sub (idx i)).corner 1) ((H_sub (idx i)).corner 3) := by
        rcases hend₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hcor_eq 0, hcor_eq 2, (hmatch (idx i)).2.2.2.1,
            (hmatch (idx i)).2.2.2.2.2.1] at hP₁_gm; exact hP₁_gm.symm
        · rw [h1, h2, hcor_eq 2, hcor_eq 0, (hmatch (idx i)).2.2.2.2.2.1,
            (hmatch (idx i)).2.2.2.1] at hP₁_gm; exact hP₁_gm
      have hdisj_gm : Disjoint V(P₂_gm) V(P₁_gm) := by
        rw [hV₁_gm, hV₂_gm, Set.disjoint_left]; intro v hv2 hv1; exact hdisjP v hv1 hv2
      have hcomp_le_G' : GM13.wallCompass G' (H_sub (idx i)) ≤ G' :=
        G'.induce_le fun v hv => by
          rcases hv with hvP | ⟨hvD, _, _, _⟩
          · exact ((hsub (idx i)).graph_le.trans hHG').vertexSet_mono
              ((H_sub (idx i)).perimeter_le.vertexSet_mono hvP)
          · exact hvD.1
      have hsub_K : V(P₂_gm) ∪ V(P₁_gm) ⊆ GM13.wallCompassVerts G' (H_sub (idx i)) :=
        Set.union_subset hP₂_gm.1.vertexSet_mono hP₁_gm.1.vertexSet_mono
      refine ⟨P₂_gm, P₁_gm, ⟨hdisj_gm,
        ⟨hP2_ends.1.trans hcomp_le_G', hP2_ends.2⟩,
        ⟨hP1_ends.1.trans hcomp_le_G', hP1_ends.2⟩⟩, hsub_K⟩
    choose P Q hPQ hsubK using hcross_ex
    have hModelG' := GM13.theorem_9_1_explicit p G' H_drawn (fun i => H_sub (idx i)) P Q
      hfig hHG' (fun i => (hsub (idx i)).1)
      (fun i j hij => le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (hdist (idx i) (idx j) (hidx_inj.ne hij)))
      hPQ
      (fun i v ⟨hv, hvH⟩ =>
        GM13.compass_inter_wall_vertexSet_subset hHG' (hsub (idx i))
          (Finset.mem_filter.mp (emb i).2).2.1 ⟨hsubK i hv, hvH⟩)
      (fun i j hij =>
        (GM13.disjoint_compass_of_dividingSubwalls hHG' (hsub (idx i)) (hsub (idx j))
          (Finset.mem_filter.mp (emb i).2).2.1 (Finset.mem_filter.mp (emb j).2).2.1
          (hdisj_H (hidx_inj.ne hij))).mono (hsubK i) (hsubK j))
    exact hnoKp (hasMinor_completeGraph_of_gm13 hG (GM13.HasGraphModel.mono hModelG' hG'G))
  -- 3. Union bound on `Fin (claim13AT p)`
  have hunion : (Finset.univ : Finset (Fin (claim13AT p))) ⊆ A_hitZ ∪ (A_ndiv ∪ (A_cross ∪ A_good)) := by
    intro a _
    by_cases hdz : Disjoint (candSubwall W a).verts (Z : Set ℕ)
    · by_cases hdiv : GM13.IsDividingSubwall G' H_drawn.toWall (H_sub a)
      · by_cases hfl : ((candSubwall W a).toDeleteVerts hdz).IsFlat
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdiv, hdz, hfl⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdiv, hdz, hfl⟩)))
      · have hnd : GM13.IsNonDividingSubwall G' H_drawn.toWall (H_sub a) := by
          unfold GM13.IsDividingSubwall at hdiv; push Not at hdiv
          exact ⟨(hsub a).1, hdiv (hsub a).1⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnd⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdz⟩)
  have hcard_le := Finset.card_le_card hunion
  have h1 := Finset.card_union_le A_hitZ (A_ndiv ∪ (A_cross ∪ A_good))
  have h2 := Finset.card_union_le A_ndiv (A_cross ∪ A_good)
  have h3 := Finset.card_union_le A_cross A_good
  simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
  have ht_def : claim13AT p = p ^ 2 + GM13.theorem_9_3_boundK p + GM13.theorem_9_1_boundK p + p.choose 2 := rfl
  have hndiv_card_lt : A_ndiv.card < GM13.theorem_9_3_boundK p := hndiv_lt
  change p ^ 2 ≤ A_good.card
  wr_omega

/-- Non-corner preservation for shifting the `a`-th candidate subwall inward by `(2, 2)` to an
`h × h` subwall inside `W : Wall G (claim13AHeight p h) (claim13AHeight p h)`. -/
lemma candSubwallInterior_nc {p h a : ℕ} (hh : 3 ≤ h) (ha : a < claim13AT p) :
    ∀ i j, i < h → j < 2 * h → isElemWallCorner h h i j = false →
      isElemWallCorner (claim13AHeight p h) (claim13AHeight p h)
        (claim13AR0 p h a + 2 + i) (claim13AJ0 p h + 2 + j) = false := by
  intro i j hi hj _
  have hr0_hi : claim13AR0 p h a + (2 * h + 3) < claim13AHeight p h := by
    have hH := claim13AHeight_sub_one_ge p h
    have h1 : (a + 2) * claim13AStep p h ≤ (claim13AT p + 1) * claim13AStep p h :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (a + 2) * claim13AStep p h = (a + 1) * claim13AStep p h + claim13AStep p h := by ring
    unfold claim13AR0 claim13AStep at *; wr_omega
  rw [isElemWallCorner_eq_false_iff]
  split_ifs <;> refine ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩

/-- The strictly interior `h × h` subwall at `(claim13AR0 p h a + 2, claim13AJ0 p h + 2)` inside
`candSubwall W a`. -/
noncomputable def candSubwallInterior {G : Graph} {p h : ℕ} (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p)) :
    Wall G h h :=
  W.properSubwall h h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)
    (by wr_omega) (by wr_omega)
    (by have := claim13AR0_j0_parity p h a.1; wr_omega)
    (by have := claim13AR0_add_le p h a.1 a.2; wr_omega)
    (by have := claim13AJ0_add_le p h; wr_omega)
    (candSubwallInterior_nc hh a.2)

lemma candSubwallInterior_isProper_cand {G : Graph} {p h : ℕ} (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p)) :
    (candSubwallInterior hh W a).IsStrictlyInteriorProperSubwall (candSubwall W a) := by
  refine ⟨2, 2, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, ?_, ?_⟩
  · intro i j hi hj hc
    have hnc_mid : isElemWallCorner (2 * h + 3) (2 * h + 3) (2 + i) (2 + j) = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;>
        exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
    refine ⟨hnc_mid, ?_⟩
    have h1 := W.properSubwall_vertMap h h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)
      (by wr_omega) (by wr_omega) (by have := claim13AR0_j0_parity p h a.1; wr_omega)
      (by have := claim13AR0_add_le p h a.1 a.2; wr_omega) (by have := claim13AJ0_add_le p h; wr_omega)
      (candSubwallInterior_nc hh a.2) (i := i) (j := j) hj
    have h2 := W.properSubwall_vertMap (2 * h + 3) (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
      (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
      (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)
      (i := 2 + i) (j := 2 + j) (by wr_omega)
    change (candSubwallInterior hh W a).subdiv.vertMap (gridVertex (2 * h) i j) =
      (candSubwall W a).subdiv.vertMap (gridVertex (2 * (2 * h + 3)) (2 + i) (2 + j))
    dsimp only [candSubwallInterior, candSubwall]
    rw [h1, h2]
    congr 1; congr 1 <;> wr_omega
  · intro i₁ j₁ i₂ j₂ he
    have h1 := W.properSubwall_edgePath h h (claim13AR0 p h a.1 + 2) (claim13AJ0 p h + 2)
      (by wr_omega) (by wr_omega) (by have := claim13AR0_j0_parity p h a.1; wr_omega)
      (by have := claim13AR0_add_le p h a.1 a.2; wr_omega) (by have := claim13AJ0_add_le p h; wr_omega)
      (candSubwallInterior_nc hh a.2) (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂) he.2.1 he.2.2.2.1
    have h2 := W.properSubwall_edgePath (2 * h + 3) (2 * h + 3) (claim13AR0 p h a.1) (claim13AJ0 p h)
      (by wr_omega) (by wr_omega) (claim13AR0_j0_parity p h a.1)
      (claim13AR0_add_le p h a.1 a.2) (claim13AJ0_add_le p h) (candSubwall_nc a.2)
      (i₁ := 2 + i₁) (j₁ := 2 + j₁) (i₂ := 2 + i₂) (j₂ := 2 + j₂)
      (by have := he.2.1; wr_omega) (by have := he.2.2.2.1; wr_omega)
    dsimp only [candSubwallInterior, candSubwall]
    rw [h1, h2]
    have e1 : claim13AR0 p h a.1 + 2 + i₁ = claim13AR0 p h a.1 + (2 + i₁) := by wr_omega
    have e2 : claim13AJ0 p h + 2 + j₁ = claim13AJ0 p h + (2 + j₁) := by wr_omega
    have e3 : claim13AR0 p h a.1 + 2 + i₂ = claim13AR0 p h a.1 + (2 + i₂) := by wr_omega
    have e4 : claim13AJ0 p h + 2 + j₂ = claim13AJ0 p h + (2 + j₂) := by wr_omega
    rw [e1, e2, e3, e4]

/-- **Interior-shift soundness:** given `p ^ 2` distinct candidate indices
`sel : Fin (p ^ 2) → Fin (claim13AT p)` that are disjoint from `Z`, dividing in `G'`, and flat in
`deleteVertsGraph G Z`, shifting each inward by `(2, 2)` yields `p ^ 2` height-`h` subwalls
satisfying every conclusion of `claim_13_A`.
-/
theorem claim13A_interior_shift_sound {G : Graph} (hG : G.IsValid) {p h : ℕ} (hh : 3 ≤ h)
    (W : Wall G (claim13AHeight p h) (claim13AHeight p h))
    {H_drawn : GM13.DrawnWall ℕ ℕ} {H_sub : Fin (claim13AT p) → GM13.Wall ℕ ℕ}
    (hHG : H_drawn.graph ≤ G.toGMGraph hG)
    (hW_V : V(H_drawn.graph) = W.verts)
    (hsub : ∀ a, GM13.IsProperSubwallOf (H_sub a) H_drawn.toWall)
    (hdist : ∀ a b, a ≠ b → claim13AR p ≤ GM13.wallSubgraphDist H_drawn (H_sub a).graph (H_sub b).graph)
    (hmatch : ∀ a,
      (candSubwall W a).verts = V((H_sub a).graph) ∧
      (candSubwall W a).perimeterVerts = V((H_sub a).perimeter) ∧
      (candSubwall W a).insideVerts = (H_sub a).insideVerts)
    {Z : Finset ℕ} {sel : Fin (p ^ 2) → Fin (claim13AT p)} (hsel_inj : Function.Injective sel)
    (hsel_div : ∀ i, GM13.IsDividingSubwall
      (GM09.subgraphUnion (G.toGMGraph hG) ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph)
      H_drawn.toWall (H_sub (sel i)))
    (hsel_disj : ∀ i, Disjoint (candSubwall W (sel i)).verts (Z : Set ℕ))
    (hsel_flat : ∀ i, ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)).IsFlat) :
    let W_sub : Fin (p ^ 2) → Wall G h h := fun i => candSubwallInterior hh W (sel i)
    ∃ hdisjZ : ∀ i : Fin (p ^ 2), Disjoint (W_sub i).verts (Z : Set ℕ),
      Pairwise (fun i j : Fin (p ^ 2) => Disjoint (W_sub i).verts (W_sub j).verts) ∧
      (∀ i : Fin (p ^ 2), (W_sub i).IsProperSubwall W) ∧
      (∀ i : Fin (p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat) ∧
      (∀ i : Fin (p ^ 2), ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ∩ W.verts ⊆ (W_sub i).verts) ∧
      Pairwise (fun i j : Fin (p ^ 2) =>
        Disjoint ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts
                 ((W_sub j).toDeleteVerts (hdisjZ j)).compassVerts) := by
  intro W_sub
  let G' := GM09.subgraphUnion (G.toGMGraph hG)
    ((G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ))) H_drawn.graph
  have hle_ind : (G.toGMGraph hG).induce (V(G.toGMGraph hG) \ (Z : Set ℕ)) ≤ G.toGMGraph hG :=
    (G.toGMGraph hG).induce_le Set.sdiff_subset
  have hHG' : H_drawn.graph ≤ G' := GM09.le_subgraphUnion_right hle_ind hHG
  have hGdel_val : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
  have hr_pos : 0 < claim13AR p := by unfold claim13AR; wr_omega
  have hdisj_H : Pairwise (fun a b : Fin (claim13AT p) => Disjoint V((H_sub a).graph) V((H_sub b).graph)) :=
    fun a b hab => GM13.disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist a b hab))
  have hstrict_W : ∀ i, (W_sub i).IsStrictlyInteriorProperSubwall (candSubwall W (sel i)) :=
    fun i => candSubwallInterior_isProper_cand hh W (sel i)
  have hsub_mid : ∀ i, (W_sub i).IsProperSubwall (candSubwall W (sel i)) :=
    fun i => (hstrict_W i).toIsProperSubwall
  have hdisjZ : ∀ i, Disjoint (W_sub i).verts (Z : Set ℕ) :=
    fun i => (hsel_disj i).mono_left (hsub_mid i).verts_subset
  have hstrict_del : ∀ i,
      ((W_sub i).toDeleteVerts (hdisjZ i)).IsStrictlyInteriorProperSubwall
        ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)) := by
    intro i
    rcases hstrict_W i with ⟨r₀, j₀, hpar, hr1, hj1, hr2, hj2, hvm, hep⟩
    refine ⟨r₀, j₀, hpar, hr1, hj1, hr2, hj2, ?_, ?_⟩
    · intro r c hr hc hnc
      refine ⟨(hvm r c hr hc hnc).1, ?_⟩
      rw [Wall.toDeleteVerts_vertMap, Wall.toDeleteVerts_vertMap]
      exact (hvm r c hr hc hnc).2
    · intro i₁ j₁ i₂ j₂ he
      have he_mid : isElemWallEdge (2 * h + 3) (2 * h + 3) (r₀ + i₁) (j₀ + j₁) (r₀ + i₂) (j₀ + j₂) := by
        rcases he with ⟨hi₁, hj₁', hi₂, hj₂', hc₁, hc₂, hdir⟩
        refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, (hvm i₁ j₁ hi₁ hj₁' hc₁).1,
          (hvm i₂ j₂ hi₂ hj₂' hc₂).1, ?_⟩
        rcases hdir with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · exact Or.inl ⟨rfl, by wr_omega⟩
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
          · exact Or.inl ⟨by wr_omega, by wr_omega⟩
          · exact Or.inr ⟨by wr_omega, by wr_omega⟩
      exact Wall.toDeleteVerts_edgePath_eq_of_eq (W_sub i) (candSubwall W (sel i))
        (hdisjZ i) (hsel_disj i)
        (gridVertex_mem_elemWallVerts he.1 he.2.1 he.2.2.2.2.1)
        (gridVertex_mem_elemWallVerts he.2.2.1 he.2.2.2.1 he.2.2.2.2.2.1)
        ⟨i₁, j₁, i₂, j₂, rfl, rfl, he⟩
        (gridVertex_mem_elemWallVerts he_mid.1 he_mid.2.1 he_mid.2.2.2.2.1)
        (gridVertex_mem_elemWallVerts he_mid.2.2.1 he_mid.2.2.2.1 he_mid.2.2.2.2.2.1)
        ⟨r₀ + i₁, j₀ + j₁, r₀ + i₂, j₀ + j₂, rfl, rfl, he_mid⟩
        (hep i₁ j₁ i₂ j₂ he)
  have hflat_div : ∀ i,
      ((W_sub i).toDeleteVerts (hdisjZ i)).IsFlat ∧
      ((W_sub i).toDeleteVerts (hdisjZ i)).IsDividing ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)) :=
    fun i => (hsel_flat i).strictlyInteriorProperSubwall_flat_and_dividing hGdel_val
      (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (hstrict_del i)
  have hcomp_sub_mid : ∀ i,
      ((W_sub i).toDeleteVerts (hdisjZ i)).compassVerts ⊆
        ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)).compassVerts :=
    fun i => Wall.compassVerts_subset_of_dividing (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (hflat_div i).2
  have hmid_comp_gm : ∀ i,
      ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)).compassVerts ⊆
        GM13.wallCompassVerts G' (H_sub (sel i)) :=
    fun i => (lift_compass_path_to_gm13 hG W hHG hsub hmatch (hsel_disj i)).1
  refine ⟨hdisjZ, ?_, fun i => (hsub_mid i).trans (candSubwall_isProper W (sel i)),
    fun i => (hflat_div i).1, ?_, ?_⟩
  · intro i j hij
    have hd : Disjoint (candSubwall W (sel i)).verts (candSubwall W (sel j)).verts := by
      rw [(hmatch (sel i)).1, (hmatch (sel j)).1]; exact hdisj_H (hsel_inj.ne hij)
    exact hd.mono (hsub_mid i).verts_subset (hsub_mid j).verts_subset
  · intro i v ⟨hvC, hvW⟩
    have hv_gm : v ∈ V(GM13.wallCompass G' (H_sub (sel i))) := hmid_comp_gm i (hcomp_sub_mid i hvC)
    have hv_mid : v ∈ (candSubwall W (sel i)).verts := by
      rw [(hmatch (sel i)).1]
      exact GM13.compass_inter_wall_vertexSet_subset hHG' (hsub (sel i)) (hsel_div i)
        ⟨hv_gm, hW_V.symm ▸ hvW⟩
    have hv_mid_del : v ∈ ((candSubwall W (sel i)).toDeleteVerts (hsel_disj i)).verts := by
      rwa [(candSubwall W (sel i)).toDeleteVerts_verts (hsel_disj i)]
    by_contra hv_not_sub
    have hv_not_del : v ∉ ((W_sub i).toDeleteVerts (hdisjZ i)).verts := by
      rwa [(W_sub i).toDeleteVerts_verts (hdisjZ i)]
    exact Set.disjoint_left.mp (hflat_div i).2.2 hvC ⟨hv_mid_del, hv_not_del⟩
  · intro i j hij
    have hdisj_gm := GM13.disjoint_compass_of_dividingSubwalls hHG'
      (hsub (sel i)) (hsub (sel j)) (hsel_div i) (hsel_div j) (hdisj_H (hsel_inj.ne hij))
    exact hdisj_gm.mono ((hcomp_sub_mid i).trans (hmid_comp_gm i))
      ((hcomp_sub_mid j).trans (hmid_comp_gm j))

/-! ## 2. Word-RAM Helper 1: `markSubwallMasks` -/

/-- Fill `mSub`, `mPer`, `mIn` (each of length `n`) with `0/1` indicators of `W_sub.verts`,
`W_sub.perimeterVerts`, and `W_sub.insideVerts` for the `hp × hp` subwall at `(r0, j0)`. -/
wram_def markSubwallMasks (zeroP hP vP diffP : ℕ)
    (n, q, hp, r0, j0, oh, vh, ov, vv, mSub, mPer, mIn) {
  tmp := zeroP(mSub, n)
  tmp := zeroP(mPer, n)
  tmp := zeroP(mIn, n)
  tmp := hP(q, hp, r0, j0, oh, vh, mSub, mPer)
  tmp := vP(q, hp, r0, j0, ov, vv, mSub, mPer)
  tmp := diffP(n, mSub, mPer, mIn)
  return 0
}

def markSubwallMasksCost (n m : ℕ) : ℕ :=
  1200 * n + 600 * m + 3000

structure MarkSubwallArg where
  G : Graph
  Q : ℕ
  W : Wall G Q Q
  h' : ℕ
  r₀ : ℕ
  j₀ : ℕ
  M_sub : List ℕ
  M_per : List ℕ
  M_in : List ℕ

def markSubwallArgSpec (w : ℕ) : Spec MarkSubwallArg where
  pre := fun a args =>
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ) (mSub : ℕ) (mPer : ℕ) (mIn : ℕ),
      ⌜args = [a.G.n, a.Q, a.h', a.r₀, a.j₀, oh, vh, ov, vv, mSub, mPer, mIn] ∧
        a.G.IsValid ∧ 2 ≤ a.h' ∧ a.r₀ + a.h' ≤ a.Q ∧ a.j₀ + 2 * a.h' ≤ 2 * a.Q ∧
        a.M_sub.length = a.G.n ∧ a.M_per.length = a.G.n ∧ a.M_in.length = a.G.n ∧
        oh + a.Q * (2 * a.Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (a.Q * (2 * a.Q - 1)) < 2 ^ w ∧
        ov + (a.Q - 1) * (2 * a.Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((a.Q - 1) * (2 * a.Q)) < 2 ^ w ∧
        mSub + a.G.n < 2 ^ w ∧ mPer + a.G.n < 2 ^ w ∧ mIn + a.G.n < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.adj oh vh (a.Q * (2 * a.Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((a.Q - 1) * (2 * a.Q)) (wallVertVerts a.W) *
      Assn.list mSub a.M_sub * Assn.list mPer a.M_per * Assn.list mIn a.M_in
  post := fun a args res =>
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ) (mSub : ℕ) (mPer : ℕ) (mIn : ℕ),
      ⌜args = [a.G.n, a.Q, a.h', a.r₀, a.j₀, oh, vh, ov, vv, mSub, mPer, mIn] ∧ res = 0⌝ *
      Assn.adj oh vh (a.Q * (2 * a.Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((a.Q - 1) * (2 * a.Q)) (wallVertVerts a.W) *
      Assn.list mSub (subwallSubMask a.W a.h' a.r₀ a.j₀) *
      Assn.list mPer (subwallPerMask a.W a.h' a.r₀ a.j₀) *
      Assn.list mIn (subwallInMask a.W a.h' a.r₀ a.j₀)

theorem markSubwallMasks_meets {w : ℕ} {prog : Program} {f zeroP hP vP diffP : ℕ}
    (hproc : prog.procs[f]? = some (markSubwallMasks zeroP hP vP diffP))
    (hzero : Meets w prog zeroP ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35))
    (hh : Meets w prog hP ((markSubwallHorizSpec w).withCost fun (Q, h', _, _, fh, _, _) _ =>
      150 * start fh (Q * (2 * Q - 1)) + 300 * h' + 120))
    (hv : Meets w prog vP ((markSubwallVertSpec w).withCost fun (Q, h', _, _, fv, _, _) _ =>
      150 * start fv ((Q - 1) * (2 * Q)) + 300 * h' + 120))
    (hdiff : Meets w prog diffP ((diffMaskSpec w).withCost fun (n, _, _) _ => 60 * n + 30)) :
    Meets w prog f ((markSubwallArgSpec w).withCost fun a _ =>
      markSubwallMasksCost a.G.n a.G.m) := by
  sep_enter a with hG hh' hr hj hSlen hPlen hIlen hoh hvh hov hvv hmS hmP hmI hw2
  rcases a with ⟨G, Q, W, h', r₀, j₀, M_sub, M_per, M_in⟩
  dsimp only at *
  have hQ2 : 2 ≤ Q := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hstH := start_wallHorizVerts_le hG hQ2 W
  have hstV := start_wallVertVerts_le hG hQ2 W
  have hgrid := wall_grid_size_le hQ2 W
  have hh'_le_n : h' ≤ G.n + 2 := by
    have h1 : Q ≤ Q * (2 * Q) := Nat.le_mul_of_pos_right Q (by wr_omega)
    wr_omega
  have hHlt : ∀ e < Q * (2 * Q - 1), ∀ x ∈ wallHorizVerts W e, x < (List.replicate G.n 0).length := by
    intro e _ x hx; rw [List.length_replicate]; exact wallHorizVerts_mem_lt W e x hx
  wr_set mSub1 := subHorizSubPrefix (Q * (2 * Q - 1)) (wallHorizVerts W) Q h' r₀ j₀ (List.replicate G.n 0) h'
  wr_set mPer1 := subHorizPerPrefix (Q * (2 * Q - 1)) (wallHorizVerts W) Q h' r₀ j₀ (List.replicate G.n 0) h'
  have hS1_len : mSub1.length = G.n := by rw [length_subHorizSubPrefix, List.length_replicate]
  have hP1_len : mPer1.length = G.n := by rw [length_subHorizPerPrefix, List.length_replicate]
  have hVlt : ∀ e < (Q - 1) * (2 * Q), ∀ x ∈ wallVertVerts W e, x < mSub1.length := by
    intro e _ x hx; rw [hS1_len]; exact wallVertVerts_mem_lt W e x hx
  have hS2_len : (subwallSubMask W h' r₀ j₀).length = G.n := length_subwallSubMask W h' r₀ j₀
  have hP2_len : (subwallPerMask W h' r₀ j₀).length = G.n := length_subwallPerMask W h' r₀ j₀
  sep_step from (G.n, M_sub) -- zeroP(mSub, n)
  sep_step from (G.n, M_per) -- zeroP(mPer, n)
  sep_step from (G.n, M_in) -- zeroP(mIn, n)
  sep_step from (Q, h', r₀, j₀, wallHorizVerts W, List.replicate G.n 0, List.replicate G.n 0) -- hP
  sep_step from (Q, h', r₀, j₀, wallVertVerts W, mSub1, mPer1) -- vP
  sep_step from (G.n, subwallSubMask W h' r₀ j₀, subwallPerMask W h' r₀ j₀) -- diffP
  sep_run
  simp only [markSubwallMasksCost]; wr_omega

/-! ## 3. Word-RAM Helper 2: `markWallMasks` -/

/-- Fill `mW[0 .. n - 1]` with the indicator of `W.verts` and `we[0 .. m - 1]` with the indicator
of `W.edges` from the wall CSR arrays. -/
wram_def markWallMasks (zeroP markSliceP : ℕ)
    (n, m, q, oh, vh, ov, vv, ohe, hE, ove, vE, mW, we) {
  tmp := zeroP(mW, n)
  tmp := zeroP(we, m)
  kh := q * (q + q - 1)
  kv := (q - 1) * (q + q)
  nh := mem[oh + kh]
  nv := mem[ov + kv]
  tmp := markSliceP(vh, 0, nh, mW)
  tmp := markSliceP(vv, 0, nv, mW)
  eh := mem[ohe + kh]
  ev := mem[ove + kv]
  tmp := markSliceP(hE, 0, eh, we)
  tmp := markSliceP(vE, 0, ev, we)
  return 0
}

def markWallMasksCost (n m : ℕ) : ℕ :=
  140 * n + 240 * m + 700

structure MarkWallArg where
  G : Graph
  Q : ℕ
  W : Wall G Q Q
  M_W : List ℕ
  we : List ℕ

def markWallMasksSpec (w : ℕ) : Spec MarkWallArg where
  pre := fun a args =>
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (ohe : ℕ) (hE : ℕ) (ove : ℕ) (vE : ℕ) (mW : ℕ) (pWe : ℕ),
      ⌜args = [a.G.n, a.G.m, a.Q, oh, vh, ov, vv, ohe, hE, ove, vE, mW, pWe] ∧
        a.G.IsValid ∧ 2 ≤ a.Q ∧ a.M_W.length = a.G.n ∧ a.we.length = a.G.m ∧
        oh + a.Q * (2 * a.Q - 1) + 1 < 2 ^ w ∧
        vh + start (wallHorizVerts a.W) (a.Q * (2 * a.Q - 1)) < 2 ^ w ∧
        ov + (a.Q - 1) * (2 * a.Q) + 1 < 2 ^ w ∧
        vv + start (wallVertVerts a.W) ((a.Q - 1) * (2 * a.Q)) < 2 ^ w ∧
        ohe + a.Q * (2 * a.Q - 1) + 1 < 2 ^ w ∧
        hE + start (wallHorizEdges a.W) (a.Q * (2 * a.Q - 1)) < 2 ^ w ∧
        ove + (a.Q - 1) * (2 * a.Q) + 1 < 2 ^ w ∧
        vE + start (wallVertEdges a.W) ((a.Q - 1) * (2 * a.Q)) < 2 ^ w ∧
        mW + a.G.n < 2 ^ w ∧ pWe + a.G.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.adj oh vh (a.Q * (2 * a.Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((a.Q - 1) * (2 * a.Q)) (wallVertVerts a.W) *
      Assn.adj ohe hE (a.Q * (2 * a.Q - 1)) (wallHorizEdges a.W) *
      Assn.adj ove vE ((a.Q - 1) * (2 * a.Q)) (wallVertEdges a.W) *
      Assn.list mW a.M_W * Assn.list pWe a.we
  post := fun a args res =>
    ⨆ (oh : ℕ) (vh : ℕ) (ov : ℕ) (vv : ℕ)
      (ohe : ℕ) (hE : ℕ) (ove : ℕ) (vE : ℕ) (mW : ℕ) (pWe : ℕ)
      (M_W' : List ℕ) (we' : List ℕ),
      ⌜args = [a.G.n, a.G.m, a.Q, oh, vh, ov, vv, ohe, hE, ove, vE, mW, pWe] ∧ res = 0 ∧
        M_W'.length = a.G.n ∧ markSet M_W' = a.W.verts ∧
        we'.length = a.G.m ∧ markSet we' = a.W.edges⌝ *
      Assn.adj oh vh (a.Q * (2 * a.Q - 1)) (wallHorizVerts a.W) *
      Assn.adj ov vv ((a.Q - 1) * (2 * a.Q)) (wallVertVerts a.W) *
      Assn.adj ohe hE (a.Q * (2 * a.Q - 1)) (wallHorizEdges a.W) *
      Assn.adj ove vE ((a.Q - 1) * (2 * a.Q)) (wallVertEdges a.W) *
      Assn.list mW M_W' * Assn.list pWe we'

set_option maxHeartbeats 400000 in
theorem markWallMasks_meets {w : ℕ} {prog : Program} {f zeroP markSliceP : ℕ}
    (hproc : prog.procs[f]? = some (markWallMasks zeroP markSliceP))
    (hzero : Meets w prog zeroP ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35))
    (hmark : Meets w prog markSliceP ((markSliceSpec w).withCost fun (_, _, _, len) _ => 50 * len + 30)) :
    Meets w prog f ((markWallMasksSpec w).withCost fun a _ =>
      markWallMasksCost a.G.n a.G.m) := by
  sep_enter a with hG hQ2 hMWlen hWElen hoh hvh hov hvv hohe hhE hove hvE hmW hpWe hw2
  rcases a with ⟨G, Q, W, M_W, we⟩
  dsimp only at *
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set Kh := Q * (2 * Q - 1)
  wr_set Kv := (Q - 1) * (2 * Q)
  have h2Q : Q + Q = 2 * Q := by wr_omega
  have h2Q_lt : Q + Q < 2 ^ w := by
    have h1 : 1 * (2 * Q) ≤ (Q - 1) * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    dsimp [Kv] at hov; wr_omega
  have hstHV := start_wallHorizVerts_le hG hQ2 W
  have hstVV := start_wallVertVerts_le hG hQ2 W
  have hstHE := start_wallHorizEdges_le hG hQ2 W
  have hstVE := start_wallVertEdges_le hG hQ2 W
  have hlen_oh : (offsets Kh (wallHorizVerts W)).length = Kh + 1 := length_offsets _ _
  have hlen_ov : (offsets Kv (wallVertVerts W)).length = Kv + 1 := length_offsets _ _
  have hlen_ohe : (offsets Kh (wallHorizEdges W)).length = Kh + 1 := length_offsets _ _
  have hlen_ove : (offsets Kv (wallVertEdges W)).length = Kv + 1 := length_offsets _ _
  have hlen_vh : (targets Kh (wallHorizVerts W)).length = start (wallHorizVerts W) Kh := length_targets _ _
  have hlen_vv : (targets Kv (wallVertVerts W)).length = start (wallVertVerts W) Kv := length_targets _ _
  have hlen_hE : (targets Kh (wallHorizEdges W)).length = start (wallHorizEdges W) Kh := length_targets _ _
  have hlen_vE : (targets Kv (wallVertEdges W)).length = start (wallVertEdges W) Kv := length_targets _ _
  sep_apply (adj_eq oh vh Kh (wallHorizVerts W)).symm
  sep_apply (adj_eq ov vv Kv (wallVertVerts W)).symm
  sep_apply (adj_eq ohe hE Kh (wallHorizEdges W)).symm
  sep_apply (adj_eq ove vE Kv (wallVertEdges W)).symm
  sep_step from (G.n, M_W) -- zeroP(mW, n)
  sep_step from (G.m, we) -- zeroP(we, m)
  have hkh_lt : Q * (Q + Q - 1) < 2 ^ w := by rw [h2Q]; wr_omega
  have hkv_lt : (Q - 1) * (Q + Q) < 2 ^ w := by rw [h2Q]; wr_omega
  sep_step -- kh := q * (q + q - 1)
  have hkh_eq : Q * (Q + Q - 1) = Kh := by rw [h2Q]
  rw [hkh_eq] at hkh; subst hkh
  sep_step -- kv := (q - 1) * (q + q)
  have hkv_eq : (Q - 1) * (Q + Q) = Kv := by rw [h2Q]
  rw [hkv_eq] at hkv; subst hkv
  sep_step -- nh := mem[oh + kh]
  rw [offsets_getElem_eq (wallHorizVerts W) le_rfl] at hnh; subst hnh
  sep_step -- nv := mem[ov + kv]
  rw [offsets_getElem_eq (wallVertVerts W) le_rfl] at hnv; subst hnv
  have hltHV : ∀ t < start (wallHorizVerts W) Kh,
      (targets Kh (wallHorizVerts W)).getD (0 + t) 0 < (List.replicate G.n 0).length := by
    intro t ht; rw [List.length_replicate]
    exact targets_getD_lt_of_forall (fun e _ x hx => wallHorizVerts_mem_lt W e x hx)
      (Nat.zero_le _) le_rfl (by change t < start (wallHorizVerts W) Kh - 0; wr_omega)
  sep_step from (targets Kh (wallHorizVerts W), List.replicate G.n 0, 0, start (wallHorizVerts W) Kh)
  wr_set m1 := markSlicePrefix (targets Kh (wallHorizVerts W)) (List.replicate G.n 0) 0 (start (wallHorizVerts W) Kh)
  have hm1_len : m1.length = G.n := by simp [m1, length_markSlicePrefix]
  have hltVV : ∀ t < start (wallVertVerts W) Kv,
      (targets Kv (wallVertVerts W)).getD (0 + t) 0 < m1.length := by
    intro t ht; rw [hm1_len]
    exact targets_getD_lt_of_forall (fun e _ x hx => wallVertVerts_mem_lt W e x hx)
      (Nat.zero_le _) le_rfl (by change t < start (wallVertVerts W) Kv - 0; wr_omega)
  sep_step from (targets Kv (wallVertVerts W), m1, 0, start (wallVertVerts W) Kv)
  sep_step -- eh := mem[ohe + kh]
  rw [offsets_getElem_eq (wallHorizEdges W) le_rfl] at heh; subst heh
  sep_step -- ev := mem[ove + kv]
  rw [offsets_getElem_eq (wallVertEdges W) le_rfl] at hev; subst hev
  have hltHE : ∀ t < start (wallHorizEdges W) Kh,
      (targets Kh (wallHorizEdges W)).getD (0 + t) 0 < (List.replicate G.m 0).length := by
    intro t ht; rw [List.length_replicate]
    exact targets_getD_lt_of_forall (fun e _ x hx => wallHorizEdges_mem_lt W e x hx)
      (Nat.zero_le _) le_rfl (by change t < start (wallHorizEdges W) Kh - 0; wr_omega)
  sep_step from (targets Kh (wallHorizEdges W), List.replicate G.m 0, 0, start (wallHorizEdges W) Kh)
  wr_set e1 := markSlicePrefix (targets Kh (wallHorizEdges W)) (List.replicate G.m 0) 0 (start (wallHorizEdges W) Kh)
  have he1_len : e1.length = G.m := by simp [e1, length_markSlicePrefix]
  have hltVE : ∀ t < start (wallVertEdges W) Kv,
      (targets Kv (wallVertEdges W)).getD (0 + t) 0 < e1.length := by
    intro t ht; rw [he1_len]
    exact targets_getD_lt_of_forall (fun e _ x hx => wallVertEdges_mem_lt W e x hx)
      (Nat.zero_le _) le_rfl (by change t < start (wallVertEdges W) Kv - 0; wr_omega)
  sep_step from (targets Kv (wallVertEdges W), e1, 0, start (wallVertEdges W) Kv)
  sep_apply (adj_eq oh vh Kh (wallHorizVerts W))
  sep_apply (adj_eq ov vv Kv (wallVertVerts W))
  sep_apply (adj_eq ohe hE Kh (wallHorizEdges W))
  sep_apply (adj_eq ove vE Kv (wallVertEdges W))
  obtain ⟨hm2_len, hm2_set⟩ := markSet_wallVerts_from_csr hQ2 W
  obtain ⟨he2_len, he2_set⟩ := markSet_wallEdges_from_csr hQ2 W
  sep_run
  dsimp only [Kh, Kv] at *
  rw [hm2_len, he2_len] at *
  simp only [markWallMasksCost]; wr_omega

/-! ## 4. Word-RAM Helper 3: `masksDisjoint` -/

/-- Return `1` iff `markSet M_A` and `markSet M_B` are disjoint (`0` otherwise), in `O(n)` time. -/
wram_def masksDisjoint (n, mA, mB) {
  ok := 1
  for v in 0 .. n {
    if mem[mA + v] {
      if mem[mB + v] {
        ok := 0
      }
    }
  }
  return ok
}

def masksDisjointCost (n : ℕ) : ℕ :=
  65 * n + 40

def masksDisjointSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, M_A, M_B) args =>
    ⨆ (pA : ℕ) (pB : ℕ),
      ⌜args = [n, pA, pB] ∧ M_A.length = n ∧ M_B.length = n ∧
        pA + n < 2 ^ w ∧ pB + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pA M_A * Assn.list pB M_B
  post := fun (_n, M_A, M_B) args res =>
    ⨆ (pA : ℕ) (pB : ℕ),
      ⌜args = [M_A.length, pA, pB] ∧ (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ Disjoint (markSet M_A) (markSet M_B))⌝ *
      Assn.list pA M_A * Assn.list pB M_B

theorem masksDisjoint_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some masksDisjoint) :
    Meets w prog f ((masksDisjointSpec w).withCost fun (n, _, _) _ => masksDisjointCost n) := by
  sep_enter ⟨n, M_A, M_B⟩ with hAlen hBlen hafit hbfit hw1
  sep_step -- ok := 1
  sep_for (fun v (ok_t : ℕ) =>
    ⟨[n, pA, pB, ok_t, v],
      v ≤ n ∧ (ok_t = 0 ∨ ok_t = 1) ∧
        (ok_t = 1 ↔ ∀ u < v, ¬ (M_A.getD u 0 ≠ 0 ∧ M_B.getD u 0 ≠ 0)),
      50 * (n - v) + 15,
      [Assn.list pA M_A, Assn.list pB M_B]⟩) with ok_t
  · have hok01 : ok_t = 0 ∨ ok_t = 1 := hinv_1
    have hok_iff := hinv_2
    have hgetA : M_A[v]'(by wr_omega) = M_A.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetB : M_B[v]'(by wr_omega) = M_B.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if mem[mA + v]
    · sep_step -- if mem[mB + v]
      · sep_step -- ok := 0
        constructor
        · intro h; wr_omega
        · intro hall; exfalso; exact hall v (Nat.lt_succ_self v) ⟨by wr_omega, by wr_omega⟩
      · sep_step -- skip
        rw [hok_iff]
        constructor
        · intro hall u hu
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
          · exact hall u hu'
          · intro h; wr_omega
        · intro hall u hu; exact hall u (by wr_omega)
    · sep_step -- skip
      rw [hok_iff]
      constructor
      · intro hall u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
        · exact hall u hu'
        · intro h; wr_omega
      · intro hall u hu; exact hall u (by wr_omega)
  · sep_run
    rw [hinv_2, Set.disjoint_left]
    constructor
    · intro hall u huA huB
      exact hall u (hAlen ▸ huA.1) ⟨huA.2, huB.2⟩
    · intro hdisj u hu ⟨hA, hB⟩
      exact hdisj ⟨by wr_omega, hA⟩ ⟨by wr_omega, hB⟩
  · simp only [masksDisjointCost]; wr_omega

/-! ## 5. Word-RAM Helper 4: `readSubwallCorners` -/

/-- Read the 4 corners of the proper `hp × hp` subwall at `(r0, j0)` directly from `bt = wallBranchTable W`
into `out[0 .. 3]` in `O(1)` time. -/
wram_def readSubwallCorners (q, hp, r0, j0, bt, out) {
  wRow := q + q
  hm2 := hp + hp - 2
  odd := hp % 2
  top := r0 * wRow + j0
  bot := (r0 + hp - 1) * wRow + j0
  mem[out + 0] := mem[bt + top]
  mem[out + 1] := mem[bt + top + hm2]
  mem[out + 2] := mem[bt + bot + hm2 + odd]
  mem[out + 3] := mem[bt + bot + odd]
  return 0
}

def readSubwallCornersCost : ℕ := 90

structure ReadCornersArg where
  G : Graph
  Q : ℕ
  W : Wall G Q Q
  h' : ℕ
  r₀ : ℕ
  j₀ : ℕ
  h2 : 2 ≤ h'
  hpar : r₀ % 2 = j₀ % 2
  hr : r₀ + h' ≤ Q
  hj : j₀ + 2 * h' ≤ 2 * Q
  hnc : ∀ i j, i < h' → j < 2 * h' → isElemWallCorner h' h' i j = false →
    isElemWallCorner Q Q (r₀ + i) (j₀ + j) = false
  outL : List ℕ

def readSubwallCornersSpec (w : ℕ) : Spec ReadCornersArg where
  pre := fun a args =>
    ⨆ (bt : ℕ) (out : ℕ),
      ⌜args = [a.Q, a.h', a.r₀, a.j₀, bt, out] ∧
        a.outL.length = 4 ∧
        bt + a.Q * (2 * a.Q) < 2 ^ w ∧ out + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list bt (wallBranchTable a.W) * Assn.list out a.outL
  post := fun a args res =>
    let W_sub := a.W.properSubwall a.h' a.h' a.r₀ a.j₀ (by have := a.h2; wr_omega) (by have := a.h2; wr_omega)
      a.hpar a.hr a.hj a.hnc
    ⨆ (bt : ℕ) (out : ℕ),
      ⌜args = [a.Q, a.h', a.r₀, a.j₀, bt, out] ∧ res = 0⌝ *
      Assn.list bt (wallBranchTable a.W) *
      Assn.list out [W_sub.corner 0, W_sub.corner 1, W_sub.corner 2, W_sub.corner 3]

set_option maxHeartbeats 400000 in
theorem readSubwallCorners_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some readSubwallCorners) :
    Meets w prog f ((readSubwallCornersSpec w).withCost fun _ _ => readSubwallCornersCost) := by
  sep_enter a with houtLen hbtfit houtfit hw2
  rcases a with ⟨G, Q, W, h', r₀, j₀, h2, hpar, hr, hj, hnc, outL⟩
  dsimp only at *
  let W_sub := W.properSubwall h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
  have hQ2 : 2 ≤ Q := by wr_omega
  have hbtLen : (wallBranchTable W).length = Q * (2 * Q) := wallBranchTable_length W
  have h2Q_le : Q + Q ≤ Q * (2 * Q) := by
    have h1 : 1 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have htop_le : r₀ * (2 * Q) + j₀ + (2 * h' - 2) < Q * (2 * Q) := by
    have h1 : (r₀ + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (r₀ + 1) * (2 * Q) = r₀ * (2 * Q) + 2 * Q := by ring
    wr_omega
  have hbot_le : (r₀ + h' - 1) * (2 * Q) + j₀ + (2 * h' - 2) + h' % 2 < Q * (2 * Q) := by
    have h1 : (r₀ + h') * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hr
    have h2 : (r₀ + h') * (2 * Q) = (r₀ + h' - 1) * (2 * Q) + 2 * Q := by
      conv_lhs => rw [show r₀ + h' = (r₀ + h' - 1) + 1 by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    wr_omega
  have hnc0 : isElemWallCorner h' h' 0 0 = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨h, _⟩ => by wr_omega⟩
  have hnc1 : isElemWallCorner h' h' 0 (2 * h' - 2) = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, h⟩ => by wr_omega, fun ⟨h, _⟩ => by wr_omega⟩
  have hnc2 : isElemWallCorner h' h' (h' - 1) (2 * h' - 2 + h' % 2) = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h, _⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
  have hnc3 : isElemWallCorner h' h' (h' - 1) (h' % 2) = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h, _⟩ => by wr_omega, fun ⟨_, h⟩ => by wr_omega⟩
  have hc0 : (wallBranchTable W)[r₀ * (2 * Q) + j₀]'(by wr_omega) = W_sub.corner 0 := by
    have := wallBranchTable_getElem W (i := r₀ + 0) (j := j₀ + 0) (by wr_omega) (by wr_omega) (hnc 0 0 (by wr_omega) (by wr_omega) hnc0)
    have hvm := W.properSubwall_vertMap h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc (i := 0) (j := 0) (by wr_omega)
    dsimp only [W_sub, Wall.corner, elemWallCorner] at hvm ⊢
    simpa [Nat.add_zero] using this.trans hvm.symm
  have hc1 : (wallBranchTable W)[r₀ * (2 * Q) + j₀ + (2 * h' - 2)]'(by wr_omega) = W_sub.corner 1 := by
    have := wallBranchTable_getElem W (i := r₀ + 0) (j := j₀ + (2 * h' - 2)) (by wr_omega) (by wr_omega)
      (hnc 0 (2 * h' - 2) (by wr_omega) (by wr_omega) hnc1)
    have hvm := W.properSubwall_vertMap h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
      (i := 0) (j := 2 * h' - 2) (by wr_omega)
    dsimp only [W_sub, Wall.corner, elemWallCorner] at hvm ⊢
    simpa [Nat.add_zero, Nat.add_assoc] using this.trans hvm.symm
  have hc2 : (wallBranchTable W)[(r₀ + h' - 1) * (2 * Q) + j₀ + (2 * h' - 2) + h' % 2]'(by wr_omega) = W_sub.corner 2 := by
    have := wallBranchTable_getElem W (i := r₀ + (h' - 1)) (j := j₀ + (2 * h' - 2 + h' % 2)) (by wr_omega) (by wr_omega)
      (hnc (h' - 1) (2 * h' - 2 + h' % 2) (by wr_omega) (by wr_omega) hnc2)
    have hvm := W.properSubwall_vertMap h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
      (i := h' - 1) (j := 2 * h' - 2 + h' % 2) (by wr_omega)
    have hite : (if h' % 2 = 0 then 2 * h' - 2 else 2 * h' - 1) = 2 * h' - 2 + h' % 2 := by
      split_ifs <;> wr_omega
    have hidx : r₀ + (h' - 1) = r₀ + h' - 1 := by wr_omega
    dsimp only [W_sub, Wall.corner, elemWallCorner] at hvm ⊢
    rw [hite]
    simpa [hidx, Nat.add_assoc] using this.trans hvm.symm
  have hc3 : (wallBranchTable W)[(r₀ + h' - 1) * (2 * Q) + j₀ + h' % 2]'(by wr_omega) = W_sub.corner 3 := by
    have := wallBranchTable_getElem W (i := r₀ + (h' - 1)) (j := j₀ + h' % 2) (by wr_omega) (by wr_omega)
      (hnc (h' - 1) (h' % 2) (by wr_omega) (by wr_omega) hnc3)
    have hvm := W.properSubwall_vertMap h' h' r₀ j₀ (by wr_omega) (by wr_omega) hpar hr hj hnc
      (i := h' - 1) (j := h' % 2) (by wr_omega)
    have hite : (if h' % 2 = 0 then 0 else 1) = h' % 2 := by split_ifs <;> wr_omega
    have hidx : r₀ + (h' - 1) = r₀ + h' - 1 := by wr_omega
    dsimp only [W_sub, Wall.corner, elemWallCorner] at hvm ⊢
    rw [hite]
    simpa [hidx, Nat.add_assoc] using this.trans hvm.symm
  have h2Q : Q + Q = 2 * Q := by wr_omega
  have h2h : h' + h' - 2 = 2 * h' - 2 := by wr_omega
  have h2h_lt : h' + h' < 2 ^ w := by wr_omega
  have htop_qq : r₀ * (Q + Q) + j₀ < 2 ^ w := by rw [h2Q]; wr_omega
  have hbot_qq : (r₀ + h' - 1) * (Q + Q) + j₀ < 2 ^ w := by rw [h2Q]; wr_omega
  sep_step -- wRow := q + q
  sep_step -- hm2 := hp + hp - 2
  sep_step -- odd := hp % 2
  sep_step -- top := r0 * wRow + j0
  sep_step -- bot := (r0 + hp - 1) * wRow + j0
  have he1 : r₀ * (Q + Q) + j₀ = r₀ * (2 * Q) + j₀ := by rw [h2Q]
  have he2 : (r₀ + h' - 1) * (Q + Q) + j₀ = (r₀ + h' - 1) * (2 * Q) + j₀ := by rw [h2Q]
  rw [he1] at htop; subst htop
  rw [he2] at hbot; subst hbot
  rw [h2h] at hhm2; subst hhm2
  sep_step -- mem[out + 0] := mem[bt + top]
  sep_step -- mem[out + 1] := mem[bt + top + hm2]
  sep_step -- mem[out + 2] := mem[bt + bot + hm2 + odd]
  sep_step -- mem[out + 3] := mem[bt + bot + odd]
  have hlist_eq : (((outL.set 0 (wallBranchTable W)[r₀ * (2 * Q) + j₀]).set 1
      (wallBranchTable W)[r₀ * (2 * Q) + j₀ + (2 * h' - 2)]).set 2
      (wallBranchTable W)[(r₀ + h' - 1) * (2 * Q) + j₀ + (2 * h' - 2) + h' % 2]).set 3
      (wallBranchTable W)[(r₀ + h' - 1) * (2 * Q) + j₀ + h' % 2] =
      [W_sub.corner 0, W_sub.corner 1, W_sub.corner 2, W_sub.corner 3] := by
    rw [hc0, hc1, hc2, hc3]
    rcases outL with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp_all
  rw [hlist_eq]
  sep_run
  unfold readSubwallCornersCost; wr_omega

end MinorDecomp.Wall
