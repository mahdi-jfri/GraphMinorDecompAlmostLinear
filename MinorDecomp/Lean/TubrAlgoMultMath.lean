module

public import MinorDecomp.Lean.TubrAlgoTrivMath
public import MinorDecomp.Lean.TangleLemmas
import MinorDecomp.Wram.FastArithHook

/-!
# Pure mathematical lemmas for Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)

This file proves the pure hypergraph and `SplitChain` preservation theorems needed by the
Word-RAM implementation of **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`)**:

* `HGraph.classCount` and `multiplicity_le_iff_classCount`: characterizes `H.multiplicity ≤ p` via
  per-vertex-set hyperedge counts, and computes `classCount` after contracting a uniform-incidence
  multiset `C` with a remaining copy.
* `mult_deg_ge_three`: proves the degree-`≥ 3` precondition of Lemma 8.3 (`sbdSplitFamily`) when
  splitting off `(L - 1)` copies from each equivalence class of size `L ≥ 3` and rank `< k` in a
  hypergraph with `|V(G)| ≥ k` and `|E(G)| ≥ 4`.
* `multSplitChain_correct`: induction over `SplitChain` (returned by `sbdSplitFamily`) proving all
  postconditions of Korhonen's Lemma 13.10:
  - every internal separation has order `< k` and is doubly tri-well-linked;
  - every internal torso other than the root `0` has `< k` vertices;
  - the root torso `0` has multiplicity `≤ 3` (in fact `≤ 2`), preserves absence of
    `(chipS p, chipH p, p)`-smallchips and `(chipH p, p)`-bigchips for all `p ≥ 1` (by
    Lemma 13.9), and preserves `k`-tangle-unbreakability (by Lemma 6.32).
-/

@[expose] public section

namespace MinorDecomp

open Finset HGraph

/-! ## Per-vertex-set multiplicity count `classCount` -/

/-- Number of hyperedges in `G` whose vertex set equals `X`. -/
def HGraph.classCount {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : HGraph V E) (X : Finset V) : ℕ :=
  (G.edges.filter fun e => G.inc e = X).card

lemma HGraph.multiplicity_le_iff_classCount {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : HGraph V E) (p : ℕ) :
    G.multiplicity ≤ p ↔ ∀ X : Finset V, G.classCount X ≤ p := by
  unfold HGraph.multiplicity HGraph.classCount
  constructor
  · intro h X
    by_cases hne : (G.edges.filter fun e => G.inc e = X).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      have he₀G : e₀ ∈ G.edges := (mem_filter.mp he₀).1
      have he₀X : G.inc e₀ = X := (mem_filter.mp he₀).2
      calc (G.edges.filter fun e => G.inc e = X).card
          = (G.edges.filter fun e => G.inc e = G.inc e₀).card := by simp [he₀X]
        _ ≤ G.edges.sup (fun e => (G.edges.filter fun e' => G.inc e' = G.inc e).card) :=
            Finset.le_sup (f := fun e => (G.edges.filter fun e' => G.inc e' = G.inc e).card) he₀G
        _ ≤ p := h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le p
  · intro h
    refine Finset.sup_le fun e _ => h (G.inc e)

lemma HGraph.HGraphIso.classCount_eq {V₁ E₁ V₂ E₂ : Type*}
    [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G : HGraph V₁ E₁} {H : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso G H fV fE) {X : Finset V₁} (hX : X ⊆ G.verts) :
    H.classCount (X.image fV) = G.classCount X := by
  unfold HGraph.classCount
  have himg : H.edges.filter (fun e' => H.inc e' = X.image fV) =
      (G.edges.filter (fun e => G.inc e = X)).image fE := by
    ext e'
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨he'H, hinc'⟩
      rw [φ.edges_eq] at he'H
      obtain ⟨e, heG, rfl⟩ := mem_image.mp he'H
      refine ⟨e, ⟨heG, ?_⟩, rfl⟩
      rw [φ.inc_eq e heG] at hinc'
      ext v
      have hv_iff : ∀ u ∈ G.verts, fV u ∈ X.image fV ↔ u ∈ X := fun u hu => by
        simp only [mem_image]
        exact ⟨fun ⟨a, ha, hab⟩ => by rw [← φ.injV (hX ha) hu hab]; exact ha,
          fun huX => ⟨u, huX, rfl⟩⟩
      constructor
      · intro hv
        have hvG : v ∈ G.verts := HGraph.mem_verts.mpr ⟨e, heG, hv⟩
        exact (hv_iff v hvG).mp (hinc' ▸ mem_image_of_mem fV hv)
      · intro hv
        have hf : fV v ∈ (G.inc e).image fV := hinc'.symm ▸ mem_image_of_mem fV hv
        obtain ⟨u, hu, huv⟩ := mem_image.mp hf
        have huG : u ∈ G.verts := HGraph.mem_verts.mpr ⟨e, heG, hu⟩
        rw [← φ.injV huG (hX hv) huv]; exact hu
    · rintro ⟨e, ⟨heG, hinc⟩, rfl⟩
      exact ⟨φ.edges_eq ▸ mem_image_of_mem fE heG, by rw [φ.inc_eq e heG, hinc]⟩
  rw [himg, card_image_of_injOn (φ.injE.mono (fun _ h => (mem_filter.mp h).1))]

lemma HGraph.HGraphIso.classCount_zero_of_not_sub {V₁ E₁ V₂ E₂ : Type*}
    [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G : HGraph V₁ E₁} {H : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (_φ : HGraphIso G H fV fE) {Y : Finset V₂} (hnot : ¬ Y ⊆ H.verts) :
    H.classCount Y = 0 := by
  unfold HGraph.classCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e' he' hinc
  apply hnot
  intro v hv
  exact HGraph.mem_verts.mpr ⟨e', he', hinc.symm ▸ hv⟩

/-- Contracting a nonempty subset `C ⊆ E(G)` whose hyperedges all have vertex set `X` (with
`bd(C) = X`) reduces `classCount X` by `C.card - 1` and leaves `classCount Y` unchanged for
every `Y ≠ X`. -/
lemma HGraph.classCount_contractSet_uniform {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : HGraph V E} {C : Finset E} {X : Finset V}
    (hC : C ⊆ G.edges) (_hCne : C.Nonempty) (hX : ∀ e ∈ C, G.inc e = X) (hbd : G.bd C = X) :
    (G.contractSet C).classCount X = G.classCount X - C.card + 1 ∧
    ∀ Y ≠ X, (G.contractSet C).classCount Y = G.classCount Y := by
  have hsub_flt : C ⊆ G.edges.filter (fun e => G.inc e = X) := fun e he =>
    mem_filter.mpr ⟨hC he, hX e he⟩
  have hnone_mem : (none : Option E) ∈ (G.contractSet C).edges := by
    simp [HGraph.contractSet]
  have hnone_inc : (G.contractSet C).inc none = X := by
    simp [HGraph.contractSet, hbd]
  constructor
  · unfold HGraph.classCount
    have hsplit : (G.contractSet C).edges.filter (fun y => (G.contractSet C).inc y = X) =
        insert none (((G.edges.filter (fun e => G.inc e = X)) \ C).image some) := by
      ext y
      cases y with
      | none => simp [hnone_mem, hnone_inc]
      | some e =>
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
        simp only [reduceCtorEq, false_or, Option.some.injEq, exists_eq_right,
          Finset.mem_sdiff, Finset.mem_filter, HGraph.contractSet]
        simp only [Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq,
          false_or, exists_eq_right, Finset.mem_sdiff]
        tauto
    rw [hsplit, card_insert_of_notMem (by simp),
      card_image_of_injOn (fun a _ b _ h => Option.some.inj h),
      card_sdiff_of_subset hsub_flt]
  · intro Y hYX
    unfold HGraph.classCount
    have hsplit : (G.contractSet C).edges.filter (fun y => (G.contractSet C).inc y = Y) =
        (G.edges.filter (fun e => G.inc e = Y)).image some := by
      ext y
      cases y with
      | none =>
        simp only [mem_filter, mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        intro h; exact hYX.symm (hnone_inc.symm.trans h.2)
      | some e =>
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [Option.some.injEq, exists_eq_right, Finset.mem_filter,
          HGraph.contractSet, Finset.mem_insert, Finset.mem_image,
          reduceCtorEq, false_or, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨he, _⟩, hi⟩ => ⟨he, hi⟩,
          fun ⟨he, hi⟩ => ⟨⟨he, fun heC => hYX.symm ((hX e heC).symm.trans hi)⟩, hi⟩⟩
    rw [hsplit, card_image_of_injOn (fun a _ b _ h => Option.some.inj h)]

/-! ## Degree `≥ 3` guarantee for Lemma 13.10's call to `sbdSplitFamily` -/

/-- If `d ≥ 4`, `k ≤ |V(G)|`, and we emit `numParts` pairwise disjoint subsets `C_0, …, C_{numParts-1}`
of `range d` (each of size `≥ 2`, uniform incidence `X_i` with `|X_i| < k`, and each leaving a
distinct untouched copy `e'_i ∈ range d \ edges` with `inc(e'_i) = X_i`), then after splitting
`C_0, …, C_{numParts-1}` off root `0`, root `0` still has degree at least `3`. -/
theorem mult_deg_ge_three {H : HGraph ℕ ℕ} {d k numParts : ℕ} {off edges : List ℕ}
    (hH_edges : H.edges = Finset.range d)
    (hd4 : 4 ≤ d) (hVk : k ≤ H.verts.card)
    (hCSR : ValidCSROff off edges numParts) (hEnd : edges.Nodup)
    (hEsub : ∀ e ∈ edges, e < d)
    (hparts : ∀ i < numParts,
      2 ≤ (csrSlice off edges i).length ∧
      ∃ X : Finset ℕ, X.card < k ∧
        (∀ e ∈ csrSlice off edges i, H.inc e = X) ∧
        ∃ e' < d, e' ∉ edges ∧ H.inc e' = X)
    (hdistinctX : ∀ i < numParts, ∀ j < numParts, i ≠ j →
      ∀ e₁ ∈ csrSlice off edges i, ∀ e₂ ∈ csrSlice off edges j, H.inc e₁ ≠ H.inc e₂) :
    3 + (csrSumLenGe2 off edges numParts - csrCntGe2 off edges numParts) ≤ d := by
  -- Since every slice has length `≥ 2`, `csrCntGe2 = numParts` and `csrSumLenGe2 = edges.length`.
  have hcnt_eq : csrCntGe2 off edges numParts = numParts := by
    unfold csrCntGe2
    have hflt : (List.range numParts).filter (fun j => decide (2 ≤ (csrSlice off edges j).length)) =
        List.range numParts := by
      rw [List.filter_eq_self]
      intro j hj; simp [(hparts j (List.mem_range.mp hj)).1]
    rw [hflt, List.length_range]
  have hsum_eq : csrSumLenGe2 off edges numParts = edges.length := by
    have hrec : ∀ m ≤ numParts, csrSumLenGe2 off edges m = off.getD m 0 := by
      intro m
      induction m with
      | zero => intro _; rw [csrSumLenGe2_zero, hCSR.2.1]
      | succ m ih =>
        intro hm
        rw [csrSumLenGe2_succ, ite_eq_left (hparts m (by wr_omega)).1, ih (by wr_omega),
          csrSlice_length hCSR (by wr_omega)]
        have hle := hCSR.2.2.2 m (by wr_omega); wr_omega
    rw [hrec numParts le_rfl, hCSR.2.2.1]
  rw [hcnt_eq, hsum_eq]
  -- Pick one witness copy `eCopy i` for each part `i < numParts`; they are distinct and outside `edges`.
  by_cases hnp0 : numParts = 0
  · subst hnp0
    have hlen0 : edges.length = 0 := by rw [← hCSR.2.2.1, hCSR.2.1]
    wr_omega
  · by_cases hnp1 : numParts = 1
    · subst hnp1
      obtain ⟨hge2, X, hXk, hXall, e', he'lt, he'not, he'X⟩ := hparts 0 (by wr_omega)
      -- Since `|X| < k ≤ |V(H)|`, some vertex `v ∈ H.verts \ X` exists, hence an edge `eStar` with `H.inc eStar ≠ X`.
      have hex_v : ∃ v ∈ H.verts, v ∉ X := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        wr_omega
      obtain ⟨v, hvH, hvNot⟩ := hex_v
      obtain ⟨eStar, heStarH, hvStar⟩ := HGraph.mem_verts.mp hvH
      have heStar_lt : eStar < d := by rw [hH_edges, Finset.mem_range] at heStarH; exact heStarH
      have heStar_neX : H.inc eStar ≠ X := fun heq => hvNot (heq ▸ hvStar)
      have heStar_not : eStar ∉ edges := fun hmem => by
        have hslice : csrSlice off edges 0 = edges := by
          unfold csrSlice; rw [hCSR.2.1, hCSR.2.2.1]; simp
        exact heStar_neX (hXall eStar (hslice.symm ▸ hmem))
      have heStar_ne' : eStar ≠ e' := fun heq => heStar_neX (heq ▸ he'X)
      have hsub : insert eStar (insert e' edges.toFinset) ⊆ Finset.range d := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact Finset.mem_range.mpr heStar_lt
        · rcases Finset.mem_insert.mp he with rfl | he
          · exact Finset.mem_range.mpr he'lt
          · exact Finset.mem_range.mpr (hEsub e (List.mem_toFinset.mp he))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [heStar_ne', heStar_not]),
        Finset.card_insert_of_notMem (by simp [he'not]),
        List.toFinset_card_of_nodup hEnd, Finset.card_range] at hcard
      wr_omega
    · -- `numParts ≥ 2`: `numParts` distinct copies outside `edges` give `edges.length + numParts ≤ d`,
      -- so `edges.length - numParts + 3 ≤ edges.length + numParts ≤ d`!
      have hcopies : ∃ f : ℕ → ℕ,
          (∀ i < numParts, f i < d ∧ f i ∉ edges) ∧
          (∀ i < numParts, ∀ j < numParts, f i = f j → i = j) := by
        choose X hXk hXall e' he'lt he'not he'X using fun i (hi : i < numParts) => (hparts i hi).2
        refine ⟨fun i => if hi : i < numParts then e' i hi else 0, ?_, ?_⟩
        · intro i hi; simp [hi, he'lt i hi, he'not i hi]
        · intro i hi j hj heq
          simp only [hi, hj, ↓reduceDIte] at heq
          by_contra hne
          have h1ne : 0 < (csrSlice off edges i).length := by have := (hparts i hi).1; wr_omega
          have h2ne : 0 < (csrSlice off edges j).length := by have := (hparts j hj).1; wr_omega
          have he1 : (csrSlice off edges i)[0]'h1ne ∈ csrSlice off edges i := List.getElem_mem h1ne
          have he2 : (csrSlice off edges j)[0]'h2ne ∈ csrSlice off edges j := List.getElem_mem h2ne
          have h1X := hXall i hi _ he1
          have h2X := hXall j hj _ he2
          exact hdistinctX i hi j hj hne _ he1 _ he2 (by rw [h1X, h2X, ← he'X i hi, ← he'X j hj, heq])
      obtain ⟨f, hf_mem, hf_inj⟩ := hcopies
      have hdisj : Disjoint ((Finset.range numParts).image f) edges.toFinset := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        exact (hf_mem i (Finset.mem_range.mp hi)).2 (List.mem_toFinset.mp h2)
      have hsub : (Finset.range numParts).image f ∪ edges.toFinset ⊆ Finset.range d := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_range.mpr (hf_mem i (Finset.mem_range.mp hi)).1
        · exact Finset.mem_range.mpr (hEsub e (List.mem_toFinset.mp h2))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn (fun a ha b hb h =>
          hf_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h),
        Finset.card_range, List.toFinset_card_of_nodup hEnd, Finset.card_range] at hcard
      wr_omega

/-! ## `SplitChain` correctness for Lemma 13.10 -/

/-- State predicate carried inductively across the `SplitChain` of Lemma 13.10. -/
private structure MultChainInv (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState)
    (Cs : List (List ℕ)) : Prop where
  validAdh : S.ValidAdh G
  t0_act : 0 < S.capN ∧ S.nActive.getD 0 0 = 1 ∧ S.nIsLeaf.getD 0 0 = 0
  t0_deg : 2 ≤ S.activeTree.degree ⟨0, t0_act.1, t0_act.2.1⟩
  seps : ∀ x y : S.ActiveNode, S.activeTree.Adj x y →
    2 ≤ S.activeTree.degree x → 2 ≤ S.activeTree.degree y →
    (validAdh.valid.toSBD.adh x y).card < k ∧ G.IsDoublyTriWellLinked (validAdh.valid.toSBD.edgeSide x y)
  other_lt : ∀ z : S.ActiveNode, 2 ≤ S.activeTree.degree z → z.1 ≠ 0 →
    (validAdh.valid.toSBD.torso z).verts.card < k
  root_normal : (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsNormal
  root_noSmall : ∀ p ≥ 1,
    (∀ D : Finset ℕ, ¬ G.IsSmallChip (chipS p) (chipH p) p D) →
    ∀ D : Finset S.ActiveNode, ¬ (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsSmallChip (chipS p) (chipH p) p D
  root_noBig : ∀ p ≥ 1,
    (∀ D : Finset ℕ, ¬ G.IsBigChip (chipH p) p D) →
    ∀ D : Finset S.ActiveNode, ¬ (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsBigChip (chipH p) p D
  root_tubr : G.IsTangleUnbreakable k →
    (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).IsTangleUnbreakable k
  /-- Every remaining part `C ∈ Cs` consists of edges still in `S.torsoEdgeSet 0`, pairwise
  disjoint across `Cs`, each with uniform incidence `X` (`|X| < k`) in `toSBD.torso 0`, and with
  an untouched remaining copy `e' ∈ S.torsoEdgeSet 0` outside all parts of `Cs`. -/
  parts_ok : ∀ i (hi : i < Cs.length),
    let C := Cs[i]'hi
    C.Nodup ∧ 2 ≤ C.length ∧ (∀ e ∈ C, e ∈ S.torsoEdgeSet 0) ∧
    ∃ X : Finset ℕ, X.card < k ∧
      (∀ e ∈ C, ((S.torsoHGraph 0).inc e).image (fun lv => S.vGlob.getD lv 0) = X) ∧
      (∃ e' ∈ S.torsoEdgeSet 0, (∀ C' ∈ Cs, e' ∉ C') ∧
        ((S.torsoHGraph 0).inc e').image (fun lv => S.vGlob.getD lv 0) = X)
  parts_disj : ∀ i (hi : i < Cs.length), ∀ j (hj : j < Cs.length), i ≠ j →
    Disjoint (Cs[i]'hi).toFinset (Cs[j]'hj).toFinset
  /-- For every vertex set `Y` in `toSBD.torso 0`, either `Y` is covered by some remaining part
  `C ∈ Cs` with `classCount (toSBD.torso 0) Y ≤ C.length + 1`, or `classCount (toSBD.torso 0) Y ≤ 2`. -/
  mult_bound : ∀ Y : Finset ℕ,
    (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).classCount Y ≤ 2 ∨
    ∃ (i : ℕ) (hi : i < Cs.length),
      (∀ e ∈ Cs[i]'hi, ((S.torsoHGraph 0).inc e).image (fun lv => S.vGlob.getD lv 0) = Y) ∧
      (validAdh.valid.toSBD.torso ⟨0, t0_act.1, t0_act.2.1⟩).classCount Y ≤ (Cs[i]'hi).length + 1

set_option maxHeartbeats 800000 in
/-- Single-step induction of `MultChainInv` across `IsSplitState S S₁ 0 C mapOut`. -/
private lemma multChainInv_step {G : HGraph ℕ ℕ} {k : ℕ} {S S₁ : SBDState}
    {C : List ℕ} {Cs : List (List ℕ)} {mapOut : List ℕ}
    (_hk : 1 ≤ k) (hinv : MultChainInv G k S (C :: Cs))
    (hSp : IsSplitState S S₁ 0 C mapOut) (hVA1 : S₁.ValidAdh G) :
    MultChainInv G k S₁ Cs := by
  classical
  let hVA0 := hinv.validAdh
  let hV0 := hVA0.valid
  let hV1 := hVA1.valid
  let t0 : hV0.toSBD.ι := ⟨0, hinv.t0_act.1, hinv.t0_act.2.1⟩
  obtain ⟨hV1_raw, tCN1, tN1, π, htCN1, htN1, hπ, _, hSO⟩ := isSplitState_valid hVA0 hSp
  have hV1_eq : hV1_raw = hV1 := Subsingleton.elim _ _
  subst hV1_eq
  have h0_ne_nN : 0 ≠ S.nodeNext := by
    have := hV0.active_lt 0 hinv.t0_act.1 hinv.t0_act.2.1; wr_omega
  have ht0_act1 : 0 < S₁.capN ∧ S₁.nActive.getD 0 0 = 1 ∧ S₁.nIsLeaf.getD 0 0 = 0 :=
    ⟨hSp.capN_eq.symm ▸ hinv.t0_act.1,
     by rw [hSp.nActive_other 0 h0_ne_nN]; exact hinv.t0_act.2.1,
     by rw [hSp.nIsLeaf_other 0 h0_ne_nN]; exact hinv.t0_act.2.2⟩
  have htN1_eq : tN1 = ⟨0, ht0_act1.1, ht0_act1.2.1⟩ := Subtype.ext htN1
  have ht0_deg1 : 2 ≤ S₁.activeTree.degree ⟨0, ht0_act1.1, ht0_act1.2.1⟩ := by
    rw [← htN1_eq]; exact hSO.contracted.deg_v
  -- Extract properties of `C` in `T0 := hV0.toSBD.torso t0` via `SBDState.torsoHGraph_iso_toSBD_torso`.
  obtain ⟨hCnd, hCge2, hCsub, X, hXk, hCX, eCopy, heCopyT, heCopyNot, heCopyX⟩ :=
    hinv.parts_ok 0 (Nat.zero_lt_succ _)
  dsimp only [List.getElem_cons_zero] at hCnd hCge2 hCsub hCX
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 hinv.t0_deg
  let fE0 : ℕ → hV0.toSBD.ι := arenaEdgeNbr hV0 t0 hinv.t0_deg
  let C_nbrs : Finset hV0.toSBD.ι := C.toFinset.image fE0
  have hC_nbrs_sub : C_nbrs ⊆ (hV0.toSBD.torso t0).edges := hSO.C_sub
  have hC_nbrs_card : C_nbrs.card = C.length := by
    rw [card_image_of_injOn (φ0.injE.mono (fun e he => hCsub e (List.mem_toFinset.mp he))),
      List.toFinset_card_of_nodup hCnd]
  have hC_nbrs_ne : C_nbrs.Nonempty := Finset.card_pos.mp (by wr_omega)
  have hC_nbrs_inc : ∀ s ∈ C_nbrs, (hV0.toSBD.torso t0).inc s = X := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hs
    have heC := List.mem_toFinset.mp he
    rw [φ0.inc_eq e (hCsub e heC)]
    exact hCX e heC
  have heCopy_nbr_compl : fE0 eCopy ∈ (hV0.toSBD.torso t0).compl C_nbrs := by
    rw [HGraph.mem_compl]
    refine ⟨φ0.edges_eq ▸ mem_image_of_mem fE0 heCopyT, fun hmem => ?_⟩
    obtain ⟨e, he, heq⟩ := mem_image.mp hmem
    have heC := List.mem_toFinset.mp he
    have := φ0.injE (hCsub e heC) heCopyT heq
    exact heCopyNot C List.mem_cons_self (this ▸ heC)
  have heCopy_nbr_inc : (hV0.toSBD.torso t0).inc (fE0 eCopy) = X := by
    rw [φ0.inc_eq eCopy heCopyT]; exact heCopyX
  -- Apply `multViolator_with_copy_props` on `T0 := hV0.toSBD.torso t0`!
  have hmprops := multViolator_with_copy_props hC_nbrs_sub hC_nbrs_ne hC_nbrs_inc
    ⟨fE0 eCopy, heCopy_nbr_compl, heCopy_nbr_inc⟩
  have hC_lam_lt : (hV0.toSBD.torso t0).lam C_nbrs < k := by
    unfold HGraph.lam; rw [hmprops.1]; exact hXk
  -- Transfer `lam < k` and `IsDoublyTriWellLinked` back to `S.torsoHGraph 0` for `isSplitState_preserves_dtwl_lt`.
  have hC_sub_hg : C.toFinset ⊆ (S.torsoHGraph 0).edges := fun e he => hCsub e (List.mem_toFinset.mp he)
  have hC_lam_hg : (S.torsoHGraph 0).lam C.toFinset < k := by
    rw [← φ0.lam_eq hC_sub_hg]; exact hC_lam_lt
  have hC_dtwl_hg : (S.torsoHGraph 0).IsDoublyTriWellLinked C.toFinset :=
    (φ0.isDoublyTriWellLinked_iff hC_sub_hg).mp hmprops.2.1
  -- Internal separations of `S₁` have order `< k` and are doubly tri-well-linked!
  have hseps1 := isSplitState_preserves_dtwl_lt hVA0 hSp hinv.seps hC_lam_hg hC_dtwl_hg hVA1
  -- Torso isomorphisms from `isSplitOf_torsos`:
  obtain ⟨⟨gR, hIsoR⟩, ⟨gC, hIsoC⟩, hOtherIso⟩ := SuperbranchDecomp.isSplitOf_torsos hSO
  -- `hIsoR : HGraphIso ((hV0.toSBD.torso t0).contractSet C_nbrs) (hV1.toSBD.torso tN1) id gR`
  -- `hIsoC : HGraphIso ((hV0.toSBD.torso t0).contractSet ((hV0.toSBD.torso t0).compl C_nbrs)) (hV1.toSBD.torso tCN1) id gC`
  -- Prove `C_nbrs` is a multiplicity-1-violator in `T0` with remaining copy `fE0 eCopy` (for Lemma 13.9).
  have hviol : (hV0.toSBD.torso t0).IsMultViolator (C.length - 1) C_nbrs :=
    ⟨hC_nbrs_sub, hC_nbrs_card.trans (by wr_omega), fun e₁ h1 e₂ h2 => (hC_nbrs_inc e₁ h1).trans (hC_nbrs_inc e₂ h2).symm⟩
  have hcopy139 : ∃ e' ∈ (hV0.toSBD.torso t0).compl C_nbrs,
      ∀ e ∈ C_nbrs, (hV0.toSBD.torso t0).inc e' = (hV0.toSBD.torso t0).inc e :=
    ⟨fE0 eCopy, heCopy_nbr_compl, fun e he => heCopy_nbr_inc.trans (hC_nbrs_inc e he).symm⟩
  -- Unsplit edge preservation helper from `SBDSplitFamily.isSplitState_unsplit_edge`:
  have hunsplit_inc : ∀ e ∈ S.torsoEdgeSet 0, e ∉ C →
      e ∈ S₁.torsoEdgeSet 0 ∧
      ((S₁.torsoHGraph 0).inc e).image (fun lv => S₁.vGlob.getD lv 0) =
        ((S.torsoHGraph 0).inc e).image (fun lv => S.vGlob.getD lv 0) := by
    intro e heT heNot
    have hu := isSplitState_unsplit_edge hVA0 hSp htCN1 htN1 hπ hSO heT heNot
    refine ⟨hu.1, ?_⟩
    have φ1 := SBDState.torsoHGraph_iso_toSBD_torso hVA1 ht0_deg1
    rw [← φ1.inc_eq e hu.1, ← φ0.inc_eq e heT]
    change hV1.toSBD.adh (arenaEdgeNbr hV1 ⟨0, ht0_act1.1, ht0_act1.2.1⟩ ht0_deg1 e) ⟨0, ht0_act1.1, ht0_act1.2.1⟩ =
      hV0.toSBD.adh (arenaEdgeNbr hV0 t0 hinv.t0_deg e) t0
    unfold SuperbranchDecomp.adh
    have hside := hu.2.2.2.2
    exact congrArg G.bd (by subst htN1_eq; exact hside)
  -- Assemble `MultChainInv G k S₁ Cs`!
  refine ⟨hVA1, ht0_act1, ht0_deg1, hseps1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `other_lt`
    intro z hz hz0
    by_cases hzC : z = tCN1
    · subst hzC
      exact (hIsoC.card_verts_eq.trans (congrArg Finset.card hmprops.2.2.1)).symm ▸ hXk
    · have hzR : z ≠ tN1 := fun h => hz0 (by rw [h, htN1])
      obtain ⟨hdeg_pi, fE, hIsoZ⟩ := hOtherIso z hz hzC hzR
      have hpi0 : (π z).1 ≠ 0 := by
        rw [hπ z]
        have hz_ne_nN : z.1 ≠ S.nodeNext := fun h => hzC (Subtype.ext (h.trans htCN1.symm))
        rw [ite_eq_right hz_ne_nN]; exact hz0
      rw [hIsoZ.card_verts_eq]
      exact hinv.other_lt (π z) hdeg_pi hpi0
  · -- `root_normal`
    exact hV1.toSBD.torso_isNormal ht0_deg1
  · -- `root_noSmall`
    intro p hp hnoS
    rw [← htN1_eq]
    have h1 := (no_chips_contractSet_of_isMultViolator_with_copy hinv.root_normal hp (by wr_omega : 1 ≤ C.length - 1)
      hviol hcopy139).1 (hinv.root_noSmall p hp hnoS)
    exact (hIsoR.no_smallChip_iff).mpr h1
  · -- `root_noBig`
    intro p hp hnoB
    rw [← htN1_eq]
    have h1 := (no_chips_contractSet_of_isMultViolator_with_copy hinv.root_normal hp (by wr_omega : 1 ≤ C.length - 1)
      hviol hcopy139).2 (hinv.root_noBig p hp hnoB)
    exact (hIsoR.no_bigChip_iff).mpr h1
  · -- `root_tubr`
    intro htubr
    rw [← htN1_eq]
    have h1 := ((hinv.root_tubr htubr).contractSet hC_nbrs_sub hmprops.2.1).1
    exact (hIsoR.isTangleUnbreakable_iff).mpr h1
  · -- `parts_ok` for `Cs`
    intro i hi
    obtain ⟨hnd, hge2, hsub, X', hX'k, hX'all, e', he'T, he'not, he'X'⟩ :=
      hinv.parts_ok (i + 1) (Nat.succ_lt_succ hi)
    have hdisj_i : Disjoint C.toFinset (Cs[i]'hi).toFinset :=
      hinv.parts_disj 0 (Nat.zero_lt_succ _) (i + 1) (Nat.succ_lt_succ hi) (by wr_omega)
    have he'_notC : e' ∉ C := he'not C List.mem_cons_self
    refine ⟨hnd, hge2, fun e he => (hunsplit_inc e (hsub e he) (fun hm =>
      Finset.disjoint_left.mp hdisj_i (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr he))).1,
      X', hX'k, fun e he => ?_, e', (hunsplit_inc e' he'T he'_notC).1,
      fun C' hC' => he'not C' (List.mem_cons_of_mem C hC'),
      (hunsplit_inc e' he'T he'_notC).2.trans he'X'⟩
    have heNotC : e ∉ C := fun hm =>
      Finset.disjoint_left.mp hdisj_i (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr he)
    exact (hunsplit_inc e (hsub e he) heNotC).2.trans (hX'all e he)
  · -- `parts_disj`
    intro i hi j hj hne
    exact hinv.parts_disj (i + 1) (Nat.succ_lt_succ hi) (j + 1) (Nat.succ_lt_succ hj) (by wr_omega)
  · -- `mult_bound`
    intro Y
    rw [← htN1_eq]
    have hcc_iso : (hV1.toSBD.torso tN1).classCount Y =
        ((hV0.toSBD.torso t0).contractSet C_nbrs).classCount Y := by
      by_cases hsubY : Y ⊆ ((hV0.toSBD.torso t0).contractSet C_nbrs).verts
      · have h1 := hIsoR.classCount_eq hsubY
        rw [Finset.image_id] at h1
        exact h1
      · have hnot1 : ¬ Y ⊆ (hV1.toSBD.torso tN1).verts := by
          rw [hIsoR.verts_eq, Finset.image_id]; exact hsubY
        rw [hIsoR.classCount_zero_of_not_sub hnot1]
        have hzero : ((hV0.toSBD.torso t0).contractSet C_nbrs).classCount Y = 0 := by
          unfold HGraph.classCount
          rw [card_eq_zero, filter_eq_empty_iff]
          intro e he hinc; apply hsubY; intro v hv; exact HGraph.mem_verts.mpr ⟨e, he, hinc.symm ▸ hv⟩
        exact hzero.symm
    rw [hcc_iso]
    have hcc_c := HGraph.classCount_contractSet_uniform hC_nbrs_sub hC_nbrs_ne hC_nbrs_inc hmprops.1
    by_cases hYX : Y = X
    · subst hYX
      have hcc_eq1 : ((hV0.toSBD.torso t0).contractSet C_nbrs).classCount Y =
          (hV0.toSBD.torso t0).classCount Y - C.length + 1 :=
        hcc_c.1.trans (congrArg (fun n => (hV0.toSBD.torso t0).classCount Y - n + 1) hC_nbrs_card)
      rcases hinv.mult_bound Y with hle2 | ⟨i, hi, hiall, hile⟩
      · left; change (hV0.toSBD.torso t0).classCount Y ≤ 2 at hle2
        exact hcc_eq1.symm ▸ (by wr_omega : (hV0.toSBD.torso t0).classCount Y - C.length + 1 ≤ 2)
      · cases i with
        | zero =>
          left; change (hV0.toSBD.torso t0).classCount Y ≤ C.length + 1 at hile
          exact hcc_eq1.symm ▸ (by wr_omega : (hV0.toSBD.torso t0).classCount Y - C.length + 1 ≤ 2)
        | succ j =>
          right
          have hj : j < Cs.length := Nat.lt_of_succ_lt_succ hi
          change (hV0.toSBD.torso t0).classCount Y ≤ (Cs[j]'hj).length + 1 at hile
          have hdisj_j : Disjoint C.toFinset (Cs[j]'hj).toFinset :=
            hinv.parts_disj 0 (Nat.zero_lt_succ _) (j + 1) hi (by wr_omega)
          refine ⟨j, hj, fun e he => ?_,
            hcc_eq1.symm ▸ (by wr_omega : (hV0.toSBD.torso t0).classCount Y - C.length + 1 ≤ (Cs[j]'hj).length + 1)⟩
          have heNotC : e ∉ C := fun hm =>
            Finset.disjoint_left.mp hdisj_j (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr he)
          have heT := (hinv.parts_ok (j + 1) hi).2.2.1 e he
          exact (hunsplit_inc e heT heNotC).2.trans (hiall e he)
    · have hcc_eq2 : ((hV0.toSBD.torso t0).contractSet C_nbrs).classCount Y =
          (hV0.toSBD.torso t0).classCount Y := hcc_c.2 Y hYX
      rcases hinv.mult_bound Y with hle2 | ⟨i, hi, hiall, hile⟩
      · left; change (hV0.toSBD.torso t0).classCount Y ≤ 2 at hle2
        exact hcc_eq2.symm ▸ hle2
      · cases i with
        | zero =>
          have h0_lt : 0 < C.length := by wr_omega
          have he0 := List.getElem_mem h0_lt
          exact (hYX ((hiall _ he0).symm.trans (hCX _ he0))).elim
        | succ j =>
          right
          have hj : j < Cs.length := Nat.lt_of_succ_lt_succ hi
          change (hV0.toSBD.torso t0).classCount Y ≤ (Cs[j]'hj).length + 1 at hile
          have hdisj_j : Disjoint C.toFinset (Cs[j]'hj).toFinset :=
            hinv.parts_disj 0 (Nat.zero_lt_succ _) (j + 1) hi (by wr_omega)
          refine ⟨j, hj, fun e he => ?_, hcc_eq2.symm ▸ hile⟩
          have heNotC : e ∉ C := fun hm =>
            Finset.disjoint_left.mp hdisj_j (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr he)
          have heT := (hinv.parts_ok (j + 1) hi).2.2.1 e he
          exact (hunsplit_inc e heT heNotC).2.trans (hiall e he)

/-- Full induction of `MultChainInv` across `SplitChain G S 0 Cs S'`. -/
private lemma multChainInv_run {G : HGraph ℕ ℕ} {k t : ℕ} {S S' : SBDState} {Cs : List (List ℕ)}
    (hk : 1 ≤ k) (ht : t = 0) (hc : SplitChain G S t Cs S') (hinv : MultChainInv G k S Cs) :
    MultChainInv G k S' [] := by
  induction hc with
  | nil _ _ => exact hinv
  | cons hSp hVA1 _ ih =>
    subst ht
    exact ih rfl (multChainInv_step hk hinv hSp hVA1)

/-- **Korhonen, Lemma 13.10 (`lem:algdecompmultihyperedges`) mathematical conclusion** for
`sbdSplitFamily` run on the compact trivial star `St0` of a normal hypergraph `Gc`:
every internal separation has order `< k` and is doubly tri-well-linked, every internal torso
other than `0` has `< k` vertices, and torso `0` has multiplicity `≤ 3`, preserves absence of
smallchips and bigchips for all `p ≥ 1`, and preserves `k`-tangle-unbreakability. -/
theorem multSplitChain_correct {Gc : HGraph ℕ ℕ} {nV k numParts : ℕ}
    {edgeIds off edges : List ℕ} {St0 St' : SBDState}
    (hk : 1 ≤ k)
    (hTriv : TrivSBDInv Gc nV edgeIds St0)
    (hCSR : ValidCSROff off edges numParts) (hEnd : edges.Nodup)
    (hEsub : ∀ e ∈ edges, e < edgeIds.length)
    (hparts : ∀ i < numParts,
      2 ≤ (csrSlice off edges i).length ∧
      ∃ X : Finset ℕ, X.card < k ∧
        (∀ e ∈ csrSlice off edges i, (St0.torsoHGraph 0).inc e = X) ∧
        ∃ e' < edgeIds.length, e' ∉ edges ∧ (St0.torsoHGraph 0).inc e' = X)
    (hmult0 : ∀ Y : Finset ℕ,
      (St0.torsoHGraph 0).classCount Y ≤ 2 ∨
      ∃ i < numParts,
        (∀ e ∈ csrSlice off edges i, (St0.torsoHGraph 0).inc e = Y) ∧
        (St0.torsoHGraph 0).classCount Y ≤ (csrSlice off edges i).length + 1)
    (hchain : SplitChain Gc St0 0 (csrBigParts off edges numParts) St') :
    ∃ hVA' : St'.ValidAdh Gc,
      (∀ x y : St'.ActiveNode, St'.activeTree.Adj x y →
        2 ≤ St'.activeTree.degree x → 2 ≤ St'.activeTree.degree y →
        (hVA'.valid.toSBD.adh x y).card < k ∧
          Gc.IsDoublyTriWellLinked (hVA'.valid.toSBD.edgeSide x y)) ∧
      (∀ z : St'.ActiveNode, 2 ≤ St'.activeTree.degree z →
        (hVA'.valid.toSBD.torso z).verts.card < k ∨
        ((hVA'.valid.toSBD.torso z).multiplicity ≤ 3 ∧
         (∀ p ≥ 1, (∀ D : Finset ℕ, ¬ Gc.IsSmallChip (chipS p) (chipH p) p D) →
           ∀ D : Finset St'.ActiveNode, ¬ (hVA'.valid.toSBD.torso z).IsSmallChip (chipS p) (chipH p) p D) ∧
         (∀ p ≥ 1, (∀ D : Finset ℕ, ¬ Gc.IsBigChip (chipH p) p D) →
           ∀ D : Finset St'.ActiveNode, ¬ (hVA'.valid.toSBD.torso z).IsBigChip (chipH p) p D) ∧
         (Gc.IsTangleUnbreakable k → (hVA'.valid.toSBD.torso z).IsTangleUnbreakable k))) := by
  classical
  obtain ⟨hVA0, hdeg2_iff, hno_int_sep, hIsoTriv⟩ := trivSBDInv_validAdh hTriv
  wr_set Cs := csrBigParts off edges numParts
  have hCs_eq : Cs = (List.range numParts).map (csrSlice off edges) := by
    unfold Cs csrBigParts
    have hflt : (List.range numParts).filter (fun j => decide (2 ≤ (csrSlice off edges j).length)) =
        List.range numParts := by
      rw [List.filter_eq_self]
      intro j hj; simp [(hparts j (List.mem_range.mp hj)).1]
    rw [hflt]
  have hCs_len : Cs.length = numParts := by rw [hCs_eq, List.length_map, List.length_range]
  have hCs_get : ∀ i (hi : i < Cs.length), Cs[i]'hi = csrSlice off edges i := fun i hi => by
    have hi' : i < numParts := hCs_len ▸ hi
    simp only [hCs_eq, List.getElem_map, List.getElem_range]
  have ht0_act : 0 < St0.capN ∧ St0.nActive.getD 0 0 = 1 ∧ St0.nIsLeaf.getD 0 0 = 0 := by
    have h0lt : 0 < St0.capN := by have := hTriv.nodeNext_eq; have := hTriv.structV.nodeNext_le; wr_omega
    refine ⟨h0lt, ?_, ?_⟩
    · rw [hTriv.nActive_eq 0 h0lt]; simp
    · rw [hTriv.nIsLeaf_eq 0 (Nat.zero_le _)]; simp
  let t0 : St0.ActiveNode := ⟨0, ht0_act.1, ht0_act.2.1⟩
  have ht0_deg : 2 ≤ St0.activeTree.degree t0 := (hdeg2_iff t0).mpr rfl
  -- In `St0`, `vGlob[lv] = lv` for all `lv < nV`, so `inc e |>.image vGlob = inc e`!
  have himg_id : ∀ e ∈ St0.torsoEdgeSet 0,
      ((St0.torsoHGraph 0).inc e).image (fun lv => St0.vGlob.getD lv 0) = (St0.torsoHGraph 0).inc e := by
    intro e he
    have he_lt : e < edgeIds.length := by
      have : e ∈ St0.hg.toHGraph.edges := by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact (hVA0.valid.arena_edge_of_half t0 ht0_deg h hh).1
      rw [hTriv.hg_edges, Finset.mem_range] at this; exact this
    rw [St0.torsoHGraph_inc_of_mem he, hTriv.hg_inc e he_lt]
    have hcongr : (Gc.inc (edgeIds.getD e 0)).image (fun lv => St0.vGlob.getD lv 0) =
        (Gc.inc (edgeIds.getD e 0)).image id := by
      refine Finset.image_congr fun lv hlv => ?_
      have heG : edgeIds.getD e 0 ∈ Gc.edges := by
        rw [← hTriv.edgeIds_eq, List.mem_toFinset, List.getD_eq_getElem _ _ he_lt]
        exact List.getElem_mem he_lt
      exact hTriv.vGlob_id lv (hTriv.G_verts_lt lv (HGraph.mem_verts.mpr ⟨_, heG, hlv⟩))
    rw [hcongr, Finset.image_id]
  -- Also `hIso_to0 : HGraphIso (St0.torsoHGraph 0) (hVA0.valid.toSBD.torso t0) id _`!
  let φ0 := SBDState.torsoHGraph_iso_toSBD_torso hVA0 ht0_deg
  have hIso_to0 : HGraphIso (St0.torsoHGraph 0) (hVA0.valid.toSBD.torso t0) id (arenaEdgeNbr hVA0.valid t0 ht0_deg) := by
    refine ⟨fun _ _ _ _ h => h, φ0.injE, φ0.edges_eq, fun e he => ?_⟩
    rw [Finset.image_id, φ0.inc_eq e he, himg_id e he]
  -- And `St0.torsoEdgeSet 0 = Finset.range edgeIds.length`!
  have htor0_edges : St0.torsoEdgeSet 0 = Finset.range edgeIds.length := by
    obtain ⟨rootSlots, hrootDLL, hrootPerm⟩ := hTriv.root_dll
    have hhe : St0.nodeHalfEdges 0 = rootSlots :=
      (slotWalk_eq_of_validSLL
        (hrootDLL.toValidSLL.mono_cap (Nat.mul_le_mul_left 2 hTriv.structV.teNext_le))
        (le_refl _)).symm
    ext e
    simp only [SBDState.torsoEdgeSet, hhe, List.mem_toFinset, List.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [hrootPerm.mem_iff, List.mem_map] at hh
      obtain ⟨j, hj, rfl⟩ := hh
      rw [(hTriv.half_root j (List.mem_range.mp hj)).2.2.2]
      exact List.mem_range.mp hj
    · intro he
      refine ⟨2 * (e + 1), hrootPerm.mem_iff.mpr (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩),
        (hTriv.half_root e he).2.2.2⟩
  -- Build initial `MultChainInv Gc k St0 Cs`!
  have hinit : MultChainInv Gc k St0 Cs := by
    refine ⟨hVA0, ht0_act, ht0_deg, ?_, ?_, hVA0.valid.toSBD.torso_isNormal ht0_deg,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy hx hy; exact (hno_int_sep hVA0 x y hxy ⟨hx, hy⟩).elim
    · intro z hz hz0; exact (hz0 ((hdeg2_iff z).mp hz)).elim
    · intro p _ hnoS
      exact (hIso_to0.no_smallChip_iff).mpr ((hIsoTriv.no_smallChip_iff).mp hnoS)
    · intro p _ hnoB
      exact (hIso_to0.no_bigChip_iff).mpr ((hIsoTriv.no_bigChip_iff).mp hnoB)
    · intro htubr
      exact (hIso_to0.isTangleUnbreakable_iff).mpr ((hIsoTriv.isTangleUnbreakable_iff).mp htubr)
    · intro i hi
      have hi' : i < numParts := hCs_len ▸ hi
      rw [hCs_get i hi]
      obtain ⟨hge2, X, hXk, hXall, e', he'lt, he'not, he'X⟩ := hparts i hi'
      refine ⟨csrSlice_nodup hEnd i, hge2,
        fun e he => by rw [htor0_edges, Finset.mem_range]; exact hEsub e (csrSlice_mem_edges he),
        X, hXk,
        fun e he => by
          have heT : e ∈ St0.torsoEdgeSet 0 := by rw [htor0_edges, Finset.mem_range]; exact hEsub e (csrSlice_mem_edges he)
          rw [himg_id e heT]; exact hXall e he,
        e', by rw [htor0_edges, Finset.mem_range]; exact he'lt,
        fun C' hC' he'C' => by
          rw [hCs_eq, List.mem_map] at hC'
          obtain ⟨j, _, rfl⟩ := hC'
          exact he'not (csrSlice_mem_edges he'C'),
        by
          have he'T : e' ∈ St0.torsoEdgeSet 0 := by rw [htor0_edges, Finset.mem_range]; exact he'lt
          rw [himg_id e' he'T]; exact he'X⟩
    · intro i hi j hj hne
      rw [hCs_get i hi, hCs_get j hj]
      exact csrSlice_disjoint hCSR hEnd (hCs_len ▸ hi) (hCs_len ▸ hj) hne
    · intro Y
      have hcc_eq : (hVA0.valid.toSBD.torso t0).classCount Y = (St0.torsoHGraph 0).classCount Y := by
        by_cases hsubY : Y ⊆ (St0.torsoHGraph 0).verts
        · simpa only [Finset.image_id] using hIso_to0.classCount_eq hsubY
        · have hnot0 : ¬ Y ⊆ (hVA0.valid.toSBD.torso t0).verts := by
            rw [hIso_to0.verts_eq, Finset.image_id]; exact hsubY
          rw [hIso_to0.classCount_zero_of_not_sub hnot0]
          have hz : (St0.torsoHGraph 0).classCount Y = 0 := by
            unfold HGraph.classCount; rw [card_eq_zero, filter_eq_empty_iff]
            intro e he hinc; apply hsubY; intro v hv; exact HGraph.mem_verts.mpr ⟨e, he, hinc.symm ▸ hv⟩
          exact hz.symm
      rw [hcc_eq]
      rcases hmult0 Y with hle2 | ⟨i, hi, hiall, hile⟩
      · exact Or.inl hle2
      · right
        have hiC : i < Cs.length := hCs_len.symm ▸ hi
        refine ⟨i, hiC, fun e he => ?_, by rw [hCs_get i hiC]; exact hile⟩
        rw [hCs_get i hiC] at he
        have heT : e ∈ St0.torsoEdgeSet 0 := by rw [htor0_edges, Finset.mem_range]; exact hEsub e (csrSlice_mem_edges he)
        rw [himg_id e heT]; exact hiall e he
  -- Run the induction across `hchain`!
  have hfin := multChainInv_run hk rfl hchain hinit
  refine ⟨hfin.validAdh, hfin.seps, fun z hz => ?_⟩
  by_cases hz0 : z.1 = 0
  · right
    have hz_eq : z = ⟨0, hfin.t0_act.1, hfin.t0_act.2.1⟩ := Subtype.ext hz0
    rw [hz_eq]
    refine ⟨?_, hfin.root_noSmall, hfin.root_noBig, hfin.root_tubr⟩
    rw [HGraph.multiplicity_le_iff_classCount]
    intro Y
    rcases hfin.mult_bound Y with hle2 | ⟨_, hi, _, _⟩
    · wr_omega
    · simp at hi
  · exact Or.inl (hfin.other_lt z hz hz0)

end MinorDecomp
