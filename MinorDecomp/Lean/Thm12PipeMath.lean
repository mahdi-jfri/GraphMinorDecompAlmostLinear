module

public import MinorDecomp.Lean.Thm12StripMath
public import MinorDecomp.Lean.Thm12Torsos
public import MinorDecomp.Lean.Thm12Stages
public import MinorDecomp.Lean.BodlSmallOut
public import MinorDecomp.Lean.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the facts that join the stages

The proof of Theorem 1.2 runs Main Lemma 4.2, then Main Lemmas 4.3 to 4.7 in the store, then
Main Lemma 4.9 on every torso, then Main Lemma 4.8. This file proves the facts that link the
output of one stage to the input of the next, and the bounds that size the work areas.

* `H(G)` has multiplicity at most `1` when `G` is simple (`ofGraphNat_multiplicity_le_one`).
* Every vertex of a normal hypergraph lies in an adhesion of the stored decomposition, so it is
  below `capVG` (`ValidAdh.lt_capVG`). Main Lemma 4.8 needs this.
* The half-edges of the internal nodes number at most `2 teNext`
  (`sum_nodeHalfEdges_le`), so the work area and the time of the loop over the torsos are
  linear in the capacities (`ttArea_le`, `ttCost_le`).
* The work areas of Main Lemmas 4.3 and 4.6 are at most `thMr k ‖E(G)‖`, with
  `thMr k = 2 · 10⁶ · 2^{16(k+1)}` (`thMc_le`).
* The lift of the decomposition back to `G` has `4` words for each vertex without edges
  (`liftTD_encode_length`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

open SBDState DownWL

/-! ## Multiplicity -/

/-- `H(G)` has multiplicity at most `1` when `G` is simple. We move the claim for `ofGraph`
(`HGraph.ofGraph_multiplicity_le_one`) along the map `ofGraphNatEquiv`, which keeps the vertex
sets of the hyperedges. -/
lemma ofGraphNat_multiplicity_le_one {G : Graph} (hG : G.IsSimple) :
    (HGraph.ofGraphNat G).multiplicity ≤ 1 := by
  refine Finset.sup_le fun x hx => ?_
  refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
  simp only [Finset.mem_filter] at hy₁ hy₂
  let φ := HGraph.ofGraphNatEquiv G
  have hle : (HGraph.ofGraph G).edgeMult (φ ⟨x, hx⟩).1 ≤ 1 :=
    (Finset.le_sup (f := (HGraph.ofGraph G).edgeMult) (φ ⟨x, hx⟩).2).trans
      (HGraph.ofGraph_multiplicity_le_one hG)
  have hmem : ∀ y (hy : y ∈ (HGraph.ofGraphNat G).edges),
      (HGraph.ofGraphNat G).inc y = (HGraph.ofGraphNat G).inc x →
      (φ ⟨y, hy⟩).1 ∈ (HGraph.ofGraph G).edges.filter
        (fun e' => (HGraph.ofGraph G).inc e' = (HGraph.ofGraph G).inc (φ ⟨x, hx⟩).1) := by
    intro y hy hyx
    refine Finset.mem_filter.mpr ⟨(φ ⟨y, hy⟩).2, ?_⟩
    rw [HGraph.ofGraphNatEquiv_inc, HGraph.ofGraphNatEquiv_inc, hyx]
  have h := Finset.card_le_one.mp hle _ (hmem y₁ hy₁.1 hy₁.2) _ (hmem y₂ hy₂.1 hy₂.2)
  exact congrArg Subtype.val (φ.injective (Subtype.ext h))

/-! ## The vertices are below `capVG` -/

/-- **Every vertex of a normal hypergraph is below `capVG`.** Take a hyperedge `e` that holds
`v`, its leaf `ℓ`, and a neighbour `p` of `ℓ` (the tree is connected and has a second leaf, for a
second hyperedge that holds `v`, since `G` is normal). The adhesion of `ℓ p` is
`V(e) ∩ V(E(G) \ {e})`, so it holds `v`. The store keeps this adhesion as a list of vertices below
`capVG` (`adh_sll`). -/
theorem ValidAdh.lt_capVG {G : HGraph ℕ ℕ} {S : SBDState} (hVA : S.ValidAdh G)
    (hN : G.IsNormal) {v : ℕ} (hv : v ∈ G.verts) : v < S.capVG := by
  classical
  obtain ⟨hV, hadh⟩ := hVA
  obtain ⟨e, he, hve⟩ := HGraph.mem_verts.mp hv
  have h2 := hN v hv
  -- a second hyperedge `e'` that holds `v`
  obtain ⟨e', he', hne'⟩ : ∃ e' ∈ G.incEdges v, e' ≠ e := by
    by_contra hcon
    push Not at hcon
    have : G.incEdges v ⊆ {e} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    wr_omega
  have he'G : e' ∈ G.edges := (Finset.mem_filter.mp he').1
  wr_set 𝒯 := hV.toSBD with h𝒯
  let ℓ := 𝒯.lmap.symm ⟨e, he⟩
  let ℓ' := 𝒯.lmap.symm ⟨e', he'G⟩
  have hℓne : ℓ.1 ≠ ℓ'.1 := by
    intro h
    have : ℓ = ℓ' := Subtype.ext h
    have := congrArg (fun z => (𝒯.lmap z).1) this
    simp only [ℓ, ℓ', Equiv.apply_symm_apply] at this
    exact hne' this.symm
  have hT : 𝒯.tree.IsTree := 𝒯.isTree_of_nonempty ⟨ℓ.1⟩
  obtain ⟨q, -, -⟩ := hT.existsUnique_path ℓ.1 ℓ'.1
  -- the neighbour `p` of `ℓ`
  have key : ∀ (a b : 𝒯.ι), 𝒯.tree.Walk a b → a ≠ b → ∃ p, 𝒯.tree.Adj a p := by
    intro a b q hab
    cases q with
    | nil => exact (hab rfl).elim
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨p, hadj⟩ := key _ _ q hℓne
  -- `v` is in the adhesion of `ℓ p`
  have hside : 𝒯.edgeSide ℓ.1 p = {e} := by
    rw [𝒯.edgeSide_leaf ℓ.2 hadj]
    congr 1
    change (𝒯.lmap ⟨ℓ.1, ℓ.2⟩).1 = e
    simp [ℓ]
  have hvadh : v ∈ 𝒯.adh ℓ.1 p := by
    rw [𝒯.mem_adh_iff_pos_lt_total hadj, hside]
    have hf : ({e} : Finset ℕ).filter (fun x => v ∈ G.inc x) = {e} := by
      simp [hve]
    rw [hf, Finset.card_singleton]
    wr_omega
  -- the tree edge `te` of `ℓ p` in the store
  obtain ⟨-, te, hte, hor⟩ := id hadj
  have hlist := hadh te hte
  simp only at hlist
  have hmem : v ∈ ((S.teAdhSlots te).map (fun a => S.aVert.getD a 0)).toFinset := by
    rw [hlist]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le,
          (hV.te_valid te hte).2.1⟩ : S.ActiveNode) = ℓ.1 := Subtype.ext h1
      have e2 : (⟨S.hNode.getD (2 * te + 1) 0,
          lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
          (hV.te_valid te hte).2.2.2.1⟩ : S.ActiveNode) = p := Subtype.ext h2
      rw [e1, e2]; exact hvadh
    · have e1 : (⟨S.hNode.getD (2 * te) 0, lt_of_lt_of_le (hV.te_valid te hte).1 hV.nodeNext_le,
          (hV.te_valid te hte).2.1⟩ : S.ActiveNode) = p := Subtype.ext h1
      have e2 : (⟨S.hNode.getD (2 * te + 1) 0,
          lt_of_lt_of_le (hV.te_valid te hte).2.2.1 hV.nodeNext_le,
          (hV.te_valid te hte).2.2.2.1⟩ : S.ActiveNode) = ℓ.1 := Subtype.ext h2
      rw [e1, e2, 𝒯.adh_symm hadj]; exact hvadh
  rw [List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  rw [← hav]
  exact (hV.adh_sll te hte).2.2.2 a ha

/-- The primal graph of `H(PG)` has at most `capVG` vertices. -/
theorem ValidAdh.n_le_capVG {PG : Graph} {S : SBDState}
    (hVA : S.ValidAdh (HGraph.ofGraphNat PG)) (hPG : PG.IsValid)
    (hN : (HGraph.ofGraphNat PG).IsNormal) : PG.n ≤ S.capVG := by
  rcases Nat.eq_zero_or_pos PG.n with h0 | hpos
  · wr_omega
  have hv : PG.n - 1 ∈ (HGraph.ofGraphNat PG).verts := by
    rw [HGraph.ofGraphNat_verts hPG, Finset.mem_range]; wr_omega
  have := ValidAdh.lt_capVG hVA hN hv
  wr_omega

/-! ## The half-edges of the internal nodes -/

/-- The half-edges of the internal nodes below `m ≤ capN` number at most `2 teNext`: the lists
are disjoint (each half-edge has one node, `node_dll`), have no repeats, and hold half-edges
`h < 2 teNext` (an active half-edge belongs to an active tree edge below `teNext`). -/
theorem sum_nodeHalfEdges_le {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) {m : ℕ}
    (hm : m ≤ S.capN) :
    ∑ t ∈ (Finset.range m).filter S.IsIntNode, (S.nodeHalfEdges t).length ≤ 2 * S.teNext := by
  classical
  wr_set F := (Finset.range m).filter S.IsIntNode with hF
  have hlt : ∀ t ∈ F, t < S.capN ∧ S.nActive.getD t 0 = 1 := fun t ht => by
    obtain ⟨htm, hint⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_range] at htm
    exact ⟨by wr_omega, hint.1⟩
  have hnd : ∀ t ∈ F, (S.nodeHalfEdges t).Nodup := fun t ht =>
    (hV.node_dll t (hlt t ht).1 (hlt t ht).2).1.nodup
  have hsub : F.biUnion (fun t => (S.nodeHalfEdges t).toFinset) ⊆
      Finset.range (2 * S.teNext) := by
    intro h hh
    simp only [Finset.mem_biUnion, List.mem_toFinset] at hh
    obtain ⟨t, ht, hh⟩ := hh
    obtain ⟨⟨⟨_, h2, _⟩, h3⟩, _⟩ :=
      ((hV.node_dll t (hlt t ht).1 (hlt t ht).2).2.2.1 h).mp hh
    rw [Finset.mem_range]
    wr_omega
  have hdisj : ∀ t₁ ∈ F, ∀ t₂ ∈ F, t₁ ≠ t₂ →
      Disjoint (S.nodeHalfEdges t₁).toFinset (S.nodeHalfEdges t₂).toFinset := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    rw [List.mem_toFinset] at hh1 hh2
    have e1 := (((hV.node_dll t₁ (hlt t₁ ht₁).1 (hlt t₁ ht₁).2).2.2.1 h).mp hh1).2
    have e2 := (((hV.node_dll t₂ (hlt t₂ ht₂).1 (hlt t₂ ht₂).2).2.2.1 h).mp hh2).2
    exact hne (e1.symm.trans e2)
  calc ∑ t ∈ F, (S.nodeHalfEdges t).length
      = ∑ t ∈ F, (S.nodeHalfEdges t).toFinset.card :=
        Finset.sum_congr rfl fun t ht => (List.toFinset_card_of_nodup (hnd t ht)).symm
    _ = (F.biUnion fun t => (S.nodeHalfEdges t).toFinset).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range (2 * S.teNext)).card := Finset.card_le_card hsub
    _ = 2 * S.teNext := Finset.card_range _

/-- A function `f` with `f a + f 0 · a = f 1 · a + f 0` (an affine function) and `f 0 ≤ f 1` is at
most `f 1 · (a + 1)`. -/
lemma affine_le {f : ℕ → ℕ} (a : ℕ) (he : f a + f 0 * a = f 1 * a + f 0) (h01 : f 0 ≤ f 1) :
    f a ≤ f 1 * (a + 1) := by
  have h1 : f 0 * a ≤ f 1 * a := Nat.mul_le_mul_right a h01
  rw [Nat.mul_succ]
  wr_omega

lemma thTorsoX_le (k Q a : ℕ) : thTorsoX k Q a ≤ thTorsoX k Q 1 * (a + 1) :=
  affine_le (f := thTorsoX k Q) a (by unfold thTorsoX; ring)
    (by unfold thTorsoX; simp only [mul_zero, mul_one, add_zero]; wr_nlinarith)

lemma thTorsoCost_le (k Q Qc a : ℕ) :
    thTorsoCost k Q Qc a ≤ thTorsoCost k Q Qc 1 * (a + 1) :=
  affine_le (f := thTorsoCost k Q Qc) a
    (by unfold thTorsoCost thTorsoX simpleShadowCost; ring)
    (by unfold thTorsoCost thTorsoX simpleShadowCost; simp only [mul_zero, mul_one, add_zero]
        wr_nlinarith)

namespace SBDState

lemma ttArea_eq_sum (k Q : ℕ) (S : SBDState) (m : ℕ) :
    S.ttArea k Q m =
      ∑ t ∈ (Finset.range m).filter S.IsIntNode, thTorsoX k Q (S.nodeHalfEdges t).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ttArea, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]; ring
    · simp

lemma ttCost_eq_sum (k Q Qc : ℕ) (S : SBDState) (m : ℕ) :
    S.ttCost k Q Qc m =
      ∑ t ∈ (Finset.range m).filter S.IsIntNode,
        thTorsoCost k Q Qc (S.nodeHalfEdges t).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ttCost, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp)]; ring
    · simp

end SBDState

/-- A sum of `f (a t)` over the internal nodes, for `f` below `c (a + 1)`, is at most
`c (2 teNext + capN)`. -/
private lemma sum_int_le {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (f : ℕ → ℕ) (c : ℕ)
    (hf : ∀ a, f a ≤ c * (a + 1)) :
    ∑ t ∈ (Finset.range S.capN).filter S.IsIntNode, f (S.nodeHalfEdges t).length ≤
      c * (2 * S.teNext + S.capN) := by
  have hs := sum_nodeHalfEdges_le hV (le_refl S.capN)
  have hc : ((Finset.range S.capN).filter S.IsIntNode).card ≤ S.capN :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  calc ∑ t ∈ (Finset.range S.capN).filter S.IsIntNode, f (S.nodeHalfEdges t).length
      ≤ ∑ t ∈ (Finset.range S.capN).filter S.IsIntNode, c * ((S.nodeHalfEdges t).length + 1) :=
        Finset.sum_le_sum fun t _ => hf _
    _ = c * (∑ t ∈ (Finset.range S.capN).filter S.IsIntNode, (S.nodeHalfEdges t).length +
          ((Finset.range S.capN).filter S.IsIntNode).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ c * (2 * S.teNext + S.capN) := Nat.mul_le_mul_left _ (by wr_omega)

/-- **The work area of the loop over the torsos** is at most
`thTorsoX k Q 1 · (2 teNext + capN)`. -/
theorem ttArea_le {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (k Q : ℕ) :
    S.ttArea k Q S.capN ≤ thTorsoX k Q 1 * (2 * S.teNext + S.capN) := by
  rw [SBDState.ttArea_eq_sum]
  exact sum_int_le hV _ _ (thTorsoX_le k Q)

/-- **The time of the loop over the torsos** is at most
`thTorsoCost k Q Qc 1 · (2 teNext + capN)`. -/
theorem ttCost_le {G : HGraph ℕ ℕ} {S : SBDState} (hV : S.Valid G) (k Q Qc : ℕ) :
    S.ttCost k Q Qc S.capN ≤ thTorsoCost k Q Qc 1 * (2 * S.teNext + S.capN) := by
  rw [SBDState.ttCost_eq_sum]
  exact sum_int_le hV _ _ (thTorsoCost_le k Q Qc)

/-! ## The room of Main Lemmas 4.3 and 4.6 -/

/-- The coefficient of `|E(G)|` in the four room bounds of `thStages`. -/
def thMc (k : ℕ) : ℕ :=
  (2 * dwStepCost k 0 + 3 * (2 * k + 1) * dwStepCost k 1) +
    3 * (2 * k + 1) * (3 * (4 * k) + 4) +
    (2 * (2 * k + 4) + 3 * (2 * k + 1) * (4 * k + 10)) + 3 * (2 * k + 1)

/-- **The rate of the room `M`:** `2 · 10⁶ · 2^{16(k+1)}`. -/
def thMr (k : ℕ) : ℕ := 2000000 * 2 ^ (16 * (k + 1))

lemma dwTotal_le_thMc (k : ℕ) (G : HGraph ℕ ℕ) : dwTotal k G ≤ thMc k * G.edges.card := by
  unfold dwTotal; exact Nat.mul_le_mul_right _ (by unfold thMc; wr_omega)

lemma muTotalU_le_thMc (k : ℕ) (G : HGraph ℕ ℕ) :
    muTotalU k (4 * k) G ≤ thMc k * G.edges.card := by
  unfold muTotalU; exact Nat.mul_le_mul_right _ (by unfold thMc; wr_omega)

lemma muTotalT_le_thMc (k : ℕ) (G : HGraph ℕ ℕ) : muTotalT k G ≤ thMc k * G.edges.card := by
  unfold muTotalT; exact Nat.mul_le_mul_right _ (by unfold thMc; wr_omega)

lemma saBound_le_thMc (k : ℕ) (G : HGraph ℕ ℕ) : saBound k G ≤ thMc k * G.edges.card := by
  unfold saBound; exact Nat.mul_le_mul_right _ (by unfold thMc; wr_omega)

section Pow

variable (k : ℕ)

private lemma two_k_one_le : 2 * k + 1 ≤ 2 ^ (k + 1) := by
  have := Nat.lt_two_pow_self (n := k)
  rw [pow_succ]; wr_omega

private lemma four_pow_le : 2 ^ (2 * k) ≤ (2 ^ (k + 1)) ^ 2 := by
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by wr_omega)

private lemma six_pow_le : 6 ^ (2 * k) ≤ (2 ^ (k + 1)) ^ 6 := by
  calc 6 ^ (2 * k) ≤ 8 ^ (2 * k) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (6 * k) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 2 ^ ((k + 1) * 6) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    _ = (2 ^ (k + 1)) ^ 6 := pow_mul _ _ _

private lemma dwE_le {s : ℕ} (hs : s ≤ 1) : dwE k s + 1 ≤ 4 * (2 ^ (k + 1)) ^ 3 := by
  wr_set P := 2 ^ (k + 1) with hP
  have h1 : 1 ≤ P := Nat.one_le_two_pow
  have hk := two_k_one_le k
  have h4 := four_pow_le k
  rw [← hP] at hk h4
  have hE : dwE k s ≤ (2 * k + 1) * (2 ^ (2 * k) + 1) + 1 := by
    unfold dwE
    calc s * ((2 * k + 1) * (2 ^ (2 * k) + 1) + 1)
        ≤ 1 * ((2 * k + 1) * (2 ^ (2 * k) + 1) + 1) := Nat.mul_le_mul_right _ hs
      _ = _ := one_mul _
  have : (2 * k + 1) * (2 ^ (2 * k) + 1) ≤ P * (P ^ 2 + 1) := by gcongr
  wr_nlinarith

end Pow

/-- **The step budget of Lemma 9.9** is at most `300000 · P^15` with `P = 2^{k+1}`, for torsos of
size `s ≤ 1`. -/
lemma dwStepCost_le (k : ℕ) {s : ℕ} (hs : s ≤ 1) :
    dwStepCost k s ≤ 300000 * (2 ^ (k + 1)) ^ 15 := by
  have hk := two_k_one_le k
  have h4 := four_pow_le k
  have h6 := six_pow_le k
  have hE := dwE_le k hs
  wr_set P := 2 ^ (k + 1) with hP
  have h1 : 1 ≤ P := Nat.one_le_two_pow
  wr_set E := dwE k s with hEdef
  have hwl : pwWlBound (2 * k) (2 * k) E ≤ 128000 * P ^ 13 := by
    unfold pwWlBound
    calc 32000 * ((2 * k + 1) * (2 * k + 1)) * 6 ^ (2 * k) * ((2 * k + 1) * (2 * k + 1) * (E + 1))
        ≤ 32000 * (P * P) * P ^ 6 * (P * P * (4 * P ^ 3)) := by gcongr
      _ = 128000 * P ^ 13 := by ring
  have hP3 : P ^ 3 ≤ P ^ 13 := Nat.pow_le_pow_right h1 (by wr_omega)
  have hP0 : 1 ≤ P ^ 13 := Nat.one_le_pow _ _ h1
  have htest : pwTestCost (2 * k) (2 * k) E + 30 ≤ 128630 * P ^ 13 := by
    unfold pwTestCost; wr_omega
  have hpart : pwPartCost (2 * k) (2 * k) E ≤ 257320 * P ^ 15 := by
    unfold pwPartCost
    have h2 : 2 ^ (2 * k) * (pwTestCost (2 * k) (2 * k) E + 30) ≤ P ^ 2 * (128630 * P ^ 13) :=
      Nat.mul_le_mul h4 htest
    have h15 : P ^ 2 * (128630 * P ^ 13) = 128630 * P ^ 15 := by ring
    have h1' : 1 ≤ P ^ 15 := Nat.one_le_pow _ _ h1
    rw [show 2 * 2 ^ (2 * k) * (pwTestCost (2 * k) (2 * k) E + 30) =
      2 * (2 ^ (2 * k) * (pwTestCost (2 * k) (2 * k) E + 30)) by ring]
    wr_omega
  have hP315 : P ^ 3 ≤ P ^ 15 := Nat.pow_le_pow_right h1 (by wr_omega)
  have hsplit : dwSplitCost (2 * k) (2 * k) E E ≤ 289320 * P ^ 15 := by
    unfold dwSplitCost; wr_omega
  have hblk : pwBlk (2 * k * E) (2 * k * E * (2 * k)) ≤ 126 * P ^ 5 := by
    unfold pwBlk
    have hk' : 2 * k ≤ P := by wr_omega
    have hE' : E ≤ 4 * P ^ 3 := by wr_omega
    have a1 : 2 * k * E ≤ P * (4 * P ^ 3) := Nat.mul_le_mul hk' hE'
    have a2 : 2 * k * E * (2 * k) ≤ P * (4 * P ^ 3) * P := Nat.mul_le_mul a1 hk'
    have e1 : P * (4 * P ^ 3) = 4 * P ^ 4 := by ring
    have e2 : P * (4 * P ^ 3) * P = 4 * P ^ 5 := by ring
    have b1 : P ^ 4 ≤ P ^ 5 := Nat.pow_le_pow_right h1 (by wr_omega)
    have b2 : 1 ≤ P ^ 5 := Nat.one_le_pow _ _ h1
    wr_omega
  have hblk2 : 2 * 2 ^ (2 * k) * pwBlk (2 * k * E) (2 * k * E * (2 * k)) ≤ 252 * P ^ 15 := by
    have := Nat.mul_le_mul h4 hblk
    have e : P ^ 2 * (126 * P ^ 5) = 126 * P ^ 7 := by ring
    have b : P ^ 7 ≤ P ^ 15 := Nat.pow_le_pow_right h1 (by wr_omega)
    rw [show 2 * 2 ^ (2 * k) * pwBlk (2 * k * E) (2 * k * E * (2 * k)) =
      2 * (2 ^ (2 * k) * pwBlk (2 * k * E) (2 * k * E * (2 * k))) by ring]
    wr_omega
  have h1' : 1 ≤ P ^ 15 := Nat.one_le_pow _ _ h1
  unfold dwStepCost
  rw [← hEdef]
  wr_omega

/-- **The room bound:** `thMc k ≤ thMr k`. -/
theorem thMc_le (k : ℕ) : thMc k ≤ thMr k := by
  have hk := two_k_one_le k
  have d0 := dwStepCost_le k (s := 0) (by wr_omega)
  have d1 := dwStepCost_le k (s := 1) le_rfl
  wr_set P := 2 ^ (k + 1) with hP
  have h1 : 1 ≤ P := Nat.one_le_two_pow
  have hP16 : 2 ^ (16 * (k + 1)) = P ^ 16 := by rw [hP, ← pow_mul]; ring_nf
  unfold thMr thMc
  rw [hP16]
  have a1 : 3 * (2 * k + 1) * dwStepCost k 1 ≤ 3 * P * (300000 * P ^ 15) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk) d1
  have e1 : 3 * P * (300000 * P ^ 15) = 900000 * P ^ 16 := by ring
  have b15 : P ^ 15 ≤ P ^ 16 := Nat.pow_le_pow_right h1 (by wr_omega)
  have a2 : 3 * (2 * k + 1) * (3 * (4 * k) + 4) ≤ 3 * P * (6 * P) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk) (by wr_omega)
  have a3 : 3 * (2 * k + 1) * (4 * k + 10) ≤ 3 * P * (10 * P) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk) (by wr_omega)
  have e2 : 3 * P * (6 * P) = 18 * P ^ 2 := by ring
  have e3 : 3 * P * (10 * P) = 30 * P ^ 2 := by ring
  have b2 : P ^ 2 ≤ P ^ 16 := Nat.pow_le_pow_right h1 (by wr_omega)
  have b1 : P ≤ P ^ 16 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 16 := Nat.pow_le_pow_right h1 (by wr_omega)
  wr_omega

/-! ## The lift of the decomposition -/

lemma length_smCells_nil (Il : List ℕ) : (smCells (fun _ => []) Il).length = 2 * Il.length := by
  induction Il with
  | nil => rfl
  | cons u Il ih =>
    simp only [smCells, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    simp [encList] at ih ⊢
    wr_omega

/-- The lift adds `4` words for each vertex without edges: a bag `[w]` of `2` words and a tree
edge of `2` words. -/
theorem liftTD_encode_length (G : Graph) (D0 : TreeDecomp) :
    (liftTD G D0).encode.length = D0.encode.length + 4 * (isoList G).length := by
  have hN : ∀ v ∈ isoList G, incNbrList G v = [] := fun v hv => (mem_isoList.mp hv).2
  have hc : smCells (incNbrList G) (isoList G) = smCells (fun _ => []) (isoList G) := by
    unfold smCells
    congr 1
    exact List.map_congr_left fun u hu => by rw [hN u hu]
  rw [smallLiftTD_encode, hc]
  have h1 := length_smCells_nil (isoList G)
  have h2 : (smEdgeCells (List.replicate (isoList G).length 0) D0.k (isoList G).length).length =
      2 * (isoList G).length := by
    simp [smEdgeCells, mul_comm]
  have hp : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; wr_omega
  have hb : ∀ (f : ℕ → ℕ) (ls : List (List ℕ)),
      ((ls.map (List.map f)).flatMap encList).length = (ls.flatMap encList).length := by
    intro f ls
    induction ls with
    | nil => rfl
    | cons b ls ih => simp only [List.map_cons, List.flatMap_cons, List.length_append, ih,
        encList, List.length_cons, List.length_map]
  have h3 : D0.encode.length = 1 + (D0.bags.flatMap encList).length +
      (D0.treeEdges.length + D0.treeEdges.length + 1) := by
    simp only [TreeDecomp.encode, List.length_append, length_encLists, length_encPairs]
  simp only [List.length_append, List.length_cons, List.length_nil, h1, h2, hp, hb]
  rw [h3]
  wr_omega

/-- `smallLiftTD` reads `φ` only at the vertices of the bags. -/
lemma smallLiftTD_append_zeros (phl : List ℕ) (r : ℕ) (N : ℕ → List ℕ) (Il T : List ℕ)
    (D : TreeDecomp) (h : ∀ b ∈ D.bags, ∀ y ∈ b, y < phl.length) :
    smallLiftTD (phl ++ List.replicate r 0) N Il T D = smallLiftTD phl N Il T D := by
  unfold smallLiftTD
  congr 1
  congr 1
  refine List.map_congr_left fun b hb => List.map_congr_left fun y hy => ?_
  rw [List.getD_append _ _ _ _ (h b hb y hy)]

/-- When `G` has no edges, `stripG G k` is the empty graph. -/
lemma stripG_eq_empty {G : Graph} (hG : G.IsValid) (hm : G.m = 0) (k : ℕ) :
    stripG G k = emptyGraph := by
  have hn : stripN G = 0 := by
    have hc : ∀ v < G.n, v ∈ isoList G := fun v hv => by
      refine mem_isoList.mpr ⟨hv, ?_⟩
      rw [List.eq_nil_iff_forall_not_mem]
      intro u hu
      obtain ⟨e, he, -⟩ := mem_incNbrList_iff.mp hu
      have : G.edges = [] := List.eq_nil_of_length_eq_zero hm
      simp [this] at he
    by_contra hne
    obtain ⟨hv, hvl⟩ := stripPhi_mem (G := G) (x := 0) (by unfold stripN at hne ⊢; wr_omega)
    exact hvl (hc _ hv)
  have he : (stripG G k).edges = [] := by
    have := stripG_m (k := k) hG
    exact List.eq_nil_of_length_eq_zero (by rw [← Graph.m, this, hm])
  cases h : stripG G k with
  | mk n E =>
    rw [h] at he
    have : n = 0 := by rw [← stripG_n (k := k), h] at hn; exact hn
    subst this; subst he; rfl

end MinorDecomp
