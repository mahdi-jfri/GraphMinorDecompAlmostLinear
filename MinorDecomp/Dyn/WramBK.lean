module

public import MinorDecomp.Dyn.BKAutomaton
public import MinorDecomp.Dyn.WramTypicalSeq
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Core Primitives for the Bodlaender–Kloks Treewidth Automaton (`[Dyn2023, Lemma A.3]`)

This file implements and verifies the mathematical foundations, fixed-stride flat encoding, and
deterministic `WordRAM` core module (`bkCoreMod`) for evaluating the Bodlaender–Kloks treewidth
automaton `bkAutomatonDet w W` (`MinorDecomp/Dyn/BKAutomaton.lean`), taking the width parameters
`tw` and `W` as runtime word arguments (never baking `tw`, `W`, or any state table into the
program), with fixed word size.

## Main components

1. **Trunk isomorphism (`BKCharIso`) and canonical states (Section 1):**
   * `BKCharIso q₁ q₂`: trunk bijection preserving `parent`, `alpha`, and `seq`.
   * Equivalence relation and congruence lemmas with `BKState.IsValid`, `BKEdgesCovered`,
     `BKCharLe`, `BKJoin`, and `projectChar`.
   * `bkJoin_iff_same_trunk`: WLOG `qyB` and `qzB` share `qB`'s `(m, parent, alpha)` in `BKJoin`.
   * `IsCanonicalBKSeq`, `mem_allTypicalSeqs_iff`, `mem_bkTypicalSeq_iff`: exact runtime
     decidability of `allTypicalSeqs (w + 1)` via `typicalSeq s = s`.
2. **Fixed-stride flat state encoding (`encodeBKState`, `encodeBKNode`, Section 2):**
   * `bkNodeWords w W = W + 2 * w + 6`, `bkStateWords w W = 1 + bkMaxNodes W * bkNodeWords w W`.
   * Every encoded word is bounded by `max (bkMaxNodes W) (2 * w + 3)` (no exponential bitmasks),
     with injectivity (`encodeBKState_injective`) and contiguous slice lemmas.
3. **Algorithmic characterizations and computable projection model (Section 3):**
   * `parentStep_iterate_lt_m`, `isRootedParent_walk_iff`, `ancestor_walk_iff`: exact `< m`
     parent-walk characterization of `IsRootedParent` and `Ancestor`.
   * `parent_convex_iff`, `isTopNode_iff_parent_not_mem`: `O(m)` parent-convexity and top-node
     characterizations for `BKState.IsValid`.
   * `projectCharModel`, `projectCharModel_iso`: deterministic
     segment-head numbering isomorphic to `projectChar`.
   * `BKStateSetRep`, `bkStateSetRep_accept_iff`: exact root acceptance at `X = ∅`.
4. **Verified deterministic Word-RAM core module (`bkCoreMod`, `bkCoreMod_noRand`, Section 4):**
   * `sliceEqual`: in-place slice equality in `O(len + 1)` without splitting `Assn.list`.
   * `bkCoversEdge`, `bkEdgesCovRow`, `bkEdgesCov`: decides `BKEdgesCovered B J q` in
     `O(b² · (m + 1) + b + 1)`.
   * `bkSameTrunk`: decides `SameTrunk q₁ q₂` in `O(m · (W + 1) + 1)`.
   * `bkCheckParBounds`, `bkAncWalk`, `bkAncMat`: decides `IsRootedParent` and computes the
     `m × m` ancestor matrix in `O(m² + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

namespace MinorDecomp.Dyn

/-! ## Section 1: Trunk Isomorphism (`BKCharIso`), Canonical Sequences, and Same-Trunk Join -/

section BKCharIsoTheory

/-- Trunk isomorphism between two `BKState w W` states: a bijection between their trunk node
indices preserving `parent`, `alpha`, and `seq`. -/
def BKCharIso {w W : ℕ} (q₁ q₂ : BKState w W) : Prop :=
  ∃ e : Fin q₁.1.1 ≃ Fin q₂.1.1,
    (∀ i, q₂.2.parent (e i) = (q₁.2.parent i).map e) ∧
    (∀ i, q₂.2.alpha (e i) = q₁.2.alpha i) ∧
    (∀ i, q₂.2.seq (e i) = q₁.2.seq i)

lemma bkCharIso_refl {w W : ℕ} (q : BKState w W) : BKCharIso q q :=
  ⟨Equiv.refl _, fun _ => by simp, fun _ => rfl, fun _ => rfl⟩

lemma bkCharIso_symm {w W : ℕ} {q₁ q₂ : BKState w W} (h : BKCharIso q₁ q₂) :
    BKCharIso q₂ q₁ := by
  obtain ⟨e, hp, ha, hs⟩ := h
  refine ⟨e.symm, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := hp (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, Option.map_map]
    simp
  · have := ha (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := hs (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

lemma bkCharIso_trans {w W : ℕ} {q₁ q₂ q₃ : BKState w W}
    (h12 : BKCharIso q₁ q₂) (h23 : BKCharIso q₂ q₃) : BKCharIso q₁ q₃ := by
  obtain ⟨e1, hp1, ha1, hs1⟩ := h12
  obtain ⟨e2, hp2, ha2, hs2⟩ := h23
  refine ⟨e1.trans e2, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change q₃.2.parent (e2 (e1 i)) = (q₁.2.parent i).map (e2 ∘ e1)
    rw [hp2, hp1, Option.map_map]
  · change q₃.2.alpha (e2 (e1 i)) = q₁.2.alpha i
    rw [ha2, ha1]
  · change q₃.2.seq (e2 (e1 i)) = q₁.2.seq i
    rw [hs2, hs1]

lemma bkCharIso_empty_iff {w W : ℕ} {q : BKState w W} :
    BKCharIso q (emptyBKState w W) ↔ q = emptyBKState w W := by
  constructor
  · rintro ⟨e, _, _, _⟩
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_fin, emptyBKState] at hcard
    exact bkState_eq_empty_of_fst_zero hcard
  · rintro rfl; exact bkCharIso_refl _

lemma bkCharIso_to_bkCharLe {w W : ℕ} {q₁ q₂ : BKState w W} (h : BKCharIso q₁ q₂) :
    BKCharLe q₁ q₂ := by
  obtain ⟨e, hp, ha, hs⟩ := h
  exact ⟨e, hp, ha, fun i => by rw [hs i]; exact extLe_refl _⟩

lemma bkCharIso_bkCharLe_iff {w W : ℕ} {q₁ q₁' q₂ q₂' : BKState w W}
    (h1 : BKCharIso q₁ q₁') (h2 : BKCharIso q₂ q₂') :
    BKCharLe q₁ q₂ ↔ BKCharLe q₁' q₂' :=
  ⟨fun h => bkCharLe_trans (bkCharIso_to_bkCharLe (bkCharIso_symm h1))
      (bkCharLe_trans h (bkCharIso_to_bkCharLe h2)),
   fun h => bkCharLe_trans (bkCharIso_to_bkCharLe h1)
      (bkCharLe_trans h (bkCharIso_to_bkCharLe (bkCharIso_symm h2)))⟩

private lemma parentStep_map_equiv {m₁ m₂ : ℕ} (p₁ : Fin m₁ → Option (Fin m₁))
    (p₂ : Fin m₂ → Option (Fin m₂)) (e : Fin m₁ ≃ Fin m₂)
    (hpar : ∀ i, p₂ (e i) = (p₁ i).map e) :
    ∀ (k : ℕ) (o : Option (Fin m₁)),
      (parentStep p₂)^[k] (o.map e) = ((parentStep p₁)^[k] o).map e := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro o
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    cases o with
    | none => rfl
    | some i =>
      change (parentStep p₂)^[k] (p₂ (e i)) = (parentStep p₂)^[k] ((p₁ i).map e)
      rw [hpar i]

/-- If `q₁` and `q₂` are trunk-isomorphic via `e` and `q₁` has a rooted parent map (`parent 0 = none`)
and `q₂` also has `parent 0 = none`, then `e 0 = 0`, `q₂` is rooted, and `e` preserves `Ancestor`. -/
lemma bkCharIso_ancestor_iff {m₁ m₂ : ℕ} {hm₁ : 0 < m₁} {hm₂ : 0 < m₂}
    {p₁ : Fin m₁ → Option (Fin m₁)} {p₂ : Fin m₂ → Option (Fin m₂)}
    (hpar₁ : IsRootedParent hm₁ p₁) (hpar₂ : IsRootedParent hm₂ p₂)
    (e : Fin m₁ ≃ Fin m₂) (he : ∀ i, p₂ (e i) = (p₁ i).map e) (a b : Fin m₁) :
    (rootedTreeOfParent hm₁ p₁ hpar₁).Ancestor a b ↔
      (rootedTreeOfParent hm₂ p₂ hpar₂).Ancestor (e a) (e b) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hstep := parentStep_map_equiv p₁ p₂ e he k (some b)
    change (parentStep p₁)^[k] (some b) = some a at hk
    change (parentStep p₂)^[k] (some (e b)) = some (e a)
    rw [show some (e b) = (some b).map e from rfl, hstep, hk]
    rfl
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hstep := parentStep_map_equiv p₁ p₂ e he k (some b)
    change (parentStep p₂)^[k] (some (e b)) = some (e a) at hk
    rw [show some (e b) = (some b).map e from rfl, hstep] at hk
    cases hres : (parentStep p₁)^[k] (some b) with
    | none => rw [hres] at hk; cases hk
    | some x =>
      rw [hres, Option.map_some, Option.some.injEq] at hk
      change (parentStep p₁)^[k] (some b) = some a
      rw [hres, e.injective hk]

lemma bkCharIso_isValid_iff {w W b : ℕ} {q₁ q₂ : BKState w W}
    (h : BKCharIso q₁ q₂) (hroot2 : ∀ hm₂ : 0 < q₂.1.1, q₂.2.parent ⟨0, hm₂⟩ = none)
    (hroot1 : ∀ hm₁ : 0 < q₁.1.1, q₁.2.parent ⟨0, hm₁⟩ = none) :
    q₁.IsValid b ↔ q₂.IsValid b := by
  have fwd : ∀ (a c : BKState w W), BKCharIso a c →
      (∀ hm : 0 < c.1.1, c.2.parent ⟨0, hm⟩ = none) → a.IsValid b → c.IsValid b := by
    intro a c ⟨e, hp, ha, hs⟩ hr ha_val
    refine ⟨ha_val.1, ?_⟩
    have hcard : a.1.1 = c.1.1 := by simpa using Fintype.card_congr e
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceDIte]
      have h2 := ha_val.2; simp only [hb0, ↓reduceDIte] at h2; wr_omega
    · simp only [hb0, ↓reduceDIte]
      have h2 := ha_val.2; simp only [hb0, ↓reduceDIte] at h2
      obtain ⟨hma, hpara, hnd, htop, hconv⟩ := h2
      have hmc : 0 < c.1.1 := hcard ▸ hma
      have he0 : e ⟨0, hma⟩ = ⟨0, hmc⟩ := by
        have hnone : c.2.parent (e ⟨0, hma⟩) = none := by rw [hp, hpara.1]; rfl
        by_contra hne
        have hback := hp (e.symm ⟨0, hmc⟩)
        rw [Equiv.apply_symm_apply, hr hmc] at hback
        cases hpa : a.2.parent (e.symm ⟨0, hmc⟩) with
        | some p => rw [hpa] at hback; cases hback
        | none =>
          have h0 : e.symm ⟨0, hmc⟩ = ⟨0, hma⟩ := hpara.eq_zero_of_parent_none _ hpa
          exact hne (by rw [← h0, Equiv.apply_symm_apply])
      have hparc : IsRootedParent hmc c.2.parent := by
        refine ⟨hr hmc, fun j => ?_⟩
        obtain ⟨k, hk⟩ := hpara.2 (e.symm j)
        refine ⟨k, ?_⟩
        have hstep := parentStep_map_equiv a.2.parent c.2.parent e hp k (some (e.symm j))
        have hj : (some (e.symm j)).map e = some j := by simp
        rw [← hj, hstep, hk, Option.map_some, he0]
      refine ⟨hmc, hparc, ?_, ?_, ?_⟩
      · intro j
        have hnd' := hnd (e.symm j)
        have ha' := ha (e.symm j); simp only [Equiv.apply_symm_apply] at ha'
        have hs' := hs (e.symm j); simp only [Equiv.apply_symm_apply] at hs'
        rw [ha', hs']; exact hnd'
      · intro k
        obtain ⟨t, ht_mem, ht_anc⟩ := htop k
        refine ⟨e t, by rwa [ha t], fun u hu => ?_⟩
        have hkW : k.1 < W + 1 := by have := ha_val.1; wr_omega
        have hu' : ⟨k.1, hkW⟩ ∈ a.2.alpha (e.symm u) := by
          have := ha (e.symm u); simp only [Equiv.apply_symm_apply] at this; rwa [← this]
        have hanc := ht_anc (e.symm u) hu'
        have := (bkCharIso_ancestor_iff hpara hparc e hp t (e.symm u)).mp hanc
        simpa using this
      · intro k x y z hxy hyz hx hz
        have hkW : k.1 < W + 1 := by have := ha_val.1; wr_omega
        have hxy' := (bkCharIso_ancestor_iff hpara hparc e hp (e.symm x) (e.symm y)).mpr (by simpa using hxy)
        have hyz' := (bkCharIso_ancestor_iff hpara hparc e hp (e.symm y) (e.symm z)).mpr (by simpa using hyz)
        have hx' : ⟨k.1, hkW⟩ ∈ a.2.alpha (e.symm x) := by
          have := ha (e.symm x); simp only [Equiv.apply_symm_apply] at this; rwa [← this]
        have hz' : ⟨k.1, hkW⟩ ∈ a.2.alpha (e.symm z) := by
          have := ha (e.symm z); simp only [Equiv.apply_symm_apply] at this; rwa [← this]
        have hy' := hconv k (e.symm x) (e.symm y) (e.symm z) hxy' hyz' hx' hz'
        have := ha (e.symm y); simp only [Equiv.apply_symm_apply] at this; rwa [this]
  exact ⟨fwd q₁ q₂ h hroot2, fwd q₂ q₁ (bkCharIso_symm h) hroot1⟩

/-- Helper: transporting `LabeledTrunkData.compress` across a tree isomorphism `e : U₁ ≃ U₂`
yields a `BKCharIso`-equivalent state! -/
theorem compress_iso_of_equiv {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁]
    [Fintype U₂] [DecidableEq U₂] {w W : ℕ}
    (L₁ : LabeledTrunkData U₁) (L₂ : LabeledTrunkData U₂)
    (h1 : L₁.X.card ≤ W + 1) (h2 : L₂.X.card ≤ W + 1)
    (c₁ : U₁ → List ℕ) (hc₁_ne : ∀ u ∈ L₁.trunkNodes, c₁ u ≠ [])
    (hc₁_bd : ∀ u ∈ L₁.trunkNodes, ∀ x ∈ c₁ u, (L₁.α u).card + x ≤ w + 1)
    (c₂ : U₂ → List ℕ) (hc₂_ne : ∀ u ∈ L₂.trunkNodes, c₂ u ≠ [])
    (hc₂_bd : ∀ u ∈ L₂.trunkNodes, ∀ x ∈ c₂ u, (L₂.α u).card + x ≤ w + 1)
    (hX : L₁.X = L₂.X)
    (e : U₁ ≃ U₂)
    (hpar : ∀ u, L₂.T.parent (e u) = (L₁.T.parent u).map e)
    (hα : ∀ u, L₂.α (e u) = L₁.α u)
    (hc : ∀ u, c₂ (e u) = c₁ u) :
    BKCharIso (L₁.compress (w := w) (W := W) h1 c₁ hc₁_ne hc₁_bd)
              (L₂.compress (w := w) (W := W) h2 c₂ hc₂_ne hc₂_bd) := by
  have hstep : ∀ (k : ℕ) (o : Option U₁),
      L₂.T.step^[k] (o.map e) = (L₁.T.step^[k] o).map e := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro o
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      cases o with
      | none => rfl
      | some u =>
        change L₂.T.step^[k] (L₂.T.parent (e u)) = L₂.T.step^[k] ((L₁.T.parent u).map e)
        rw [hpar u]
  have hanc : ∀ a b : U₁, L₁.T.Ancestor a b ↔ L₂.T.Ancestor (e a) (e b) := by
    intro a b
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change L₂.T.step^[k] (some (e b)) = some (e a)
      rw [show some (e b) = (some b).map e from rfl, hstep, hk]; rfl
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      change L₂.T.step^[k] (some (e b)) = some (e a) at hk
      rw [show some (e b) = (some b).map e from rfl, hstep] at hk
      cases hres : L₁.T.step^[k] (some b) with
      | none => rw [hres] at hk; cases hk
      | some x => rw [hres, Option.map_some, Option.some.injEq] at hk; rw [e.injective hk]
  have htop : ∀ v (hv1 : v ∈ L₁.X) (hv2 : v ∈ L₂.X), L₂.topOf v hv2 = e (L₁.topOf v hv1) := by
    intro v hv1 hv2
    have h1a := L₁.topOf_ancestor v hv1 (by rw [← hα (e.symm (L₂.topOf v hv2)), Equiv.apply_symm_apply]; exact L₂.topOf_mem v hv2)
    have h2a := L₂.topOf_ancestor v hv2 (by rw [hα]; exact L₁.topOf_mem v hv1)
    have h1a' := (hanc _ _).mp h1a
    simp only [Equiv.apply_symm_apply] at h1a'
    exact L₂.T.ancestor_antisymm h2a h1a'
  have hterm : ∀ u : U₁, u ∈ L₁.termSet ↔ e u ∈ L₂.termSet := by
    intro u
    rw [L₁.mem_termSet_iff, L₂.mem_termSet_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hX ▸ hv, htop v hv (hX ▸ hv)⟩
    · rintro ⟨v, hv, hu⟩
      refine ⟨v, hX.symm ▸ hv, e.injective ((htop v (hX.symm ▸ hv) hv).symm.trans hu)⟩
  have hr : L₂.trunkRoot = e L₁.trunkRoot := by
    have h1_all : ∀ s ∈ L₂.termSet, L₂.T.Ancestor (e L₁.trunkRoot) s := by
      intro s hs
      have hs1 : e.symm s ∈ L₁.termSet := (hterm (e.symm s)).mpr (by simpa using hs)
      have := (hanc _ _).mp (L₁.trunkRoot_ancestor_term hs1)
      simpa using this
    have h2_all : ∀ s ∈ L₁.termSet, L₁.T.Ancestor (e.symm L₂.trunkRoot) s := by
      intro s hs
      have := L₂.trunkRoot_ancestor_term ((hterm s).mp hs)
      exact (hanc _ _).mpr (by simpa using this)
    have ha1 : L₂.T.Ancestor (e L₁.trunkRoot) L₂.trunkRoot :=
      (L₂.ancestor_trunkRoot_iff (e L₁.trunkRoot)).mpr h1_all
    have ha2 : L₂.T.Ancestor L₂.trunkRoot (e L₁.trunkRoot) := by
      have := (L₁.ancestor_trunkRoot_iff (e.symm L₂.trunkRoot)).mpr h2_all
      have := (hanc _ _).mp this
      simpa using this
    exact (L₂.T.ancestor_antisymm ha1 ha2).symm
  have htrunk : ∀ u : U₁, u ∈ L₁.trunkNodes ↔ e u ∈ L₂.trunkNodes := by
    intro u
    rw [L₁.mem_trunkNodes_iff, L₂.mem_trunkNodes_iff, hr]
    constructor
    · rintro ⟨hru, s, hs, hus⟩
      exact ⟨(hanc _ _).mp hru, e s, (hterm s).mp hs, (hanc _ _).mp hus⟩
    · rintro ⟨hru, s, hs, hus⟩
      refine ⟨(hanc _ _).mpr hru, e.symm s, (hterm _).mpr (by simpa using hs),
        (hanc _ _).mpr (by simpa using hus)⟩
  have hch_card : ∀ u : U₁, (L₂.trunkChildren (e u)).card = (L₁.trunkChildren u).card := by
    intro u
    have himg : (L₁.trunkChildren u).image e = L₂.trunkChildren (e u) := by
      ext y
      simp only [Finset.mem_image, L₁.mem_trunkChildren_iff, L₂.mem_trunkChildren_iff]
      constructor
      · rintro ⟨c, ⟨hpc, hcK⟩, rfl⟩
        exact ⟨by rw [hpar c, hpc]; rfl, (htrunk c).mp hcK⟩
      · rintro ⟨hpy, hyK⟩
        refine ⟨e.symm y, ⟨?_, (htrunk _).mpr (by simpa using hyK)⟩, Equiv.apply_symm_apply e y⟩
        have h1' := hpar (e.symm y); simp only [Equiv.apply_symm_apply] at h1'
        rw [hpy] at h1'
        cases hpe : L₁.T.parent (e.symm y) with
        | none => rw [hpe] at h1'; cases h1'
        | some p => rw [hpe, Option.map_some, Option.some.injEq] at h1'; rw [e.injective h1'.symm]
    rw [← himg, Finset.card_image_of_injective _ e.injective]
  have hcrit : ∀ u : U₁, u ∈ L₁.critNodes ↔ e u ∈ L₂.critNodes := by
    intro u
    simp only [LabeledTrunkData.critNodes, Finset.mem_filter, htrunk, hterm, hch_card]
  have hhead : ∀ u : U₁, u ∈ L₁.segHeads ↔ e u ∈ L₂.segHeads := by
    intro u
    rw [L₁.mem_segHeads_iff, L₂.mem_segHeads_iff]
    simp only [LabeledTrunkData.IsSegHead, htrunk, hcrit]
    constructor
    · rintro ⟨huK, hcr | ⟨p, hp, hpc⟩ | ⟨p, hp, hne⟩⟩
      · exact ⟨huK, Or.inl hcr⟩
      · exact ⟨huK, Or.inr (Or.inl ⟨e p, by rw [hpar u, hp]; rfl, hpc⟩)⟩
      · exact ⟨huK, Or.inr (Or.inr ⟨e p, by rw [hpar u, hp]; rfl, by rw [hα p, hα u]; exact hne⟩)⟩
    · rintro ⟨huK, hcr | ⟨p, hp, hpc⟩ | ⟨p, hp, hne⟩⟩
      · exact ⟨huK, Or.inl hcr⟩
      · have hpu : L₁.T.parent u = some (e.symm p) := by
          have h1' := hpar u; rw [hp] at h1'
          cases hpe : L₁.T.parent u with
          | none => rw [hpe] at h1'; cases h1'
          | some p0 =>
            rw [hpe, Option.map_some, Option.some.injEq] at h1'
            congr 1; exact ((e.symm_apply_eq).mpr h1').symm
        exact ⟨huK, Or.inr (Or.inl ⟨e.symm p, hpu, by simpa using hpc⟩)⟩
      · have hpu : L₁.T.parent u = some (e.symm p) := by
          have h1' := hpar u; rw [hp] at h1'
          cases hpe : L₁.T.parent u with
          | none => rw [hpe] at h1'; cases h1'
          | some p0 =>
            rw [hpe, Option.map_some, Option.some.injEq] at h1'
            congr 1; exact ((e.symm_apply_eq).mpr h1').symm
        exact ⟨huK, Or.inr (Or.inr ⟨e.symm p, hpu, by
          have h1' := hα (e.symm p); simp only [Equiv.apply_symm_apply] at h1'
          rw [← h1', ← hα u]; exact hne⟩)⟩
  have hsh : ∀ u ∈ L₁.trunkNodes, L₂.segHead (e u) = e (L₁.segHead u) := by
    intro u hu
    have hsp1 := L₁.segHead_spec hu
    have hsp2 := L₂.segHead_spec ((htrunk u).mp hu)
    have hanc1 : L₂.T.Ancestor (e (L₁.segHead u)) (e u) := (hanc _ _).mp hsp1.2.1
    rcases L₂.T.ancestor_total hanc1 hsp2.2.1 with h12 | h21
    · by_contra hne
      exact hsp1.2.2.2 (e.symm (L₂.segHead (e u))) ((hanc _ _).mpr (by simpa using h12))
        ((hanc _ _).mpr (by simpa using hsp2.2.1))
        (fun h => hne (by rw [← h, Equiv.apply_symm_apply]))
        (L₁.mem_segHeads_iff.mp ((hhead _).mpr (by simpa using hsp2.1)))
    · by_contra hne
      exact hsp2.2.2.2 (e (L₁.segHead u)) h21 hanc1 (Ne.symm hne)
        (L₂.mem_segHeads_iff.mp ((hhead _).mp hsp1.1))
  let eH : {u : U₁ // u ∈ L₁.segHeads} ≃ {v : U₂ // v ∈ L₂.segHeads} :=
    { toFun := fun x => ⟨e x.1, (hhead x.1).mp x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hhead (e.symm y.1)).mpr (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let eFin : Fin L₁.segHeads.card ≃ Fin L₂.segHeads.card :=
    L₁.headEquiv.symm.trans (eH.trans L₂.headEquiv)
  refine ⟨eFin, ?_, ?_, ?_⟩
  · intro i
    wr_set x := L₁.headEquiv.symm i
    have hinv : L₂.headEquiv.symm (eFin i) = eH x := by
      change L₂.headEquiv.symm (L₂.headEquiv (eH x)) = eH x
      exact L₂.headEquiv.symm_apply_apply _
    change (L₂.headParent (L₂.headEquiv.symm (eFin i))).map L₂.headEquiv =
      ((L₁.headParent x).map L₁.headEquiv).map eFin
    rw [hinv, Option.map_map]
    by_cases hxr : x.1 = L₁.trunkRoot
    · have h1' : x = ⟨L₁.trunkRoot, L₁.trunkRoot_mem_segHeads⟩ := Subtype.ext hxr
      have h2' : eH x = ⟨L₂.trunkRoot, L₂.trunkRoot_mem_segHeads⟩ := Subtype.ext (by simp [eH, hxr, hr])
      rw [h2', h1', L₁.headParent_root, L₂.headParent_root]; rfl
    · have hxr2 : (eH x).1 ≠ L₂.trunkRoot := fun h => hxr (e.injective (h.trans hr))
      cases hp1 : L₁.T.parent x.1 with
      | none => exact absurd hp1 (L₁.parent_ne_none_of_mem_trunkNodes (L₁.mem_segHeads_iff.mp x.2).1 hxr)
      | some p =>
        have hp2 : L₂.T.parent (eH x).1 = some (e p) := by change L₂.T.parent (e x.1) = some (e p); rw [hpar, hp1]; rfl
        rw [L₁.headParent_eq_some hxr hp1, L₂.headParent_eq_some hxr2 hp2]
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply, eFin, Equiv.trans_apply,
          Equiv.symm_apply_apply]
        congr 1
        apply Subtype.ext
        exact hsh p (L₁.parent_mem_trunkNodes (L₁.mem_segHeads_iff.mp x.2).1 hxr hp1)
  · intro i
    wr_set x := L₁.headEquiv.symm i
    have hinv : L₂.headEquiv.symm (eFin i) = eH x := L₂.headEquiv.symm_apply_apply _
    change encodeBnd (W := W) L₂.X (L₂.α (L₂.headEquiv.symm (eFin i)).1) = encodeBnd (W := W) L₁.X (L₁.α x.1)
    rw [hinv, ← hX]; exact congrArg (encodeBnd L₁.X) (hα x.1)
  · intro i
    wr_set x := L₁.headEquiv.symm i
    have hinv : L₂.headEquiv.symm (eFin i) = eH x := L₂.headEquiv.symm_apply_apply _
    apply Subtype.ext
    change typicalSeq ((L₂.segPath (L₂.headEquiv.symm (eFin i)).1).flatMap c₂) =
      typicalSeq ((L₁.segPath x.1).flatMap c₁)
    rw [hinv]
    have hpath : L₂.segPath (eH x).1 = (L₁.segPath x.1).map e := by
      have hlen1 := L₁.segPath_ne_nil x.2
      have hlen2 := L₂.segPath_ne_nil (eH x).2
      have hmem_iff : ∀ y : U₂, y ∈ L₂.segPath (eH x).1 ↔ y ∈ (L₁.segPath x.1).map e := by
        intro y
        rw [List.mem_map]
        constructor
        · intro hy
          have hsp := L₂.segPath_mem_spec (eH x).2 hy
          have hy1 : e.symm y ∈ L₁.trunkNodes := (htrunk _).mpr (by simpa using hsp.1)
          have hsh1 : L₁.segHead (e.symm y) = x.1 := by
            have := hsh (e.symm y) hy1
            simp only [Equiv.apply_symm_apply] at this
            exact e.injective (this.symm.trans hsp.2.1)
          exact ⟨e.symm y, hsh1 ▸ L₁.mem_segPath_segHead hy1, Equiv.apply_symm_apply e y⟩
        · rintro ⟨u, hu, rfl⟩
          have hsp := L₁.segPath_mem_spec x.2 hu
          have hu2 : e u ∈ L₂.trunkNodes := (htrunk u).mp hsp.1
          have hsh2 : L₂.segHead (e u) = (eH x).1 := (hsh u hsp.1).trans (congrArg e hsp.2.1)
          exact hsh2 ▸ L₂.mem_segPath_segHead hu2
      have hdepth_eq : ∀ u : U₁, L₂.T.depth (e u) = L₁.T.depth u := by
        intro u
        suffices ∀ d (v : U₁), L₁.T.depth v = d → L₂.T.depth (e v) = d from this _ u rfl
        intro d
        induction d with
        | zero =>
          intro v hv
          have hv_r : v = L₁.T.root := (L₁.T.depth_eq_zero_iff).mp hv
          have hp2 : L₂.T.parent (e v) = none := by rw [hpar, hv_r, L₁.T.parent_root]; rfl
          exact (L₂.T.depth_eq_zero_iff).mpr (L₂.T.parent_eq_none_iff.mp hp2)
        | succ d ih =>
          intro v hv
          cases hp1 : L₁.T.parent v with
          | none =>
            rw [L₁.T.parent_eq_none_iff.mp hp1, L₁.T.depth_root] at hv; wr_omega
          | some p =>
            have hdp : L₁.T.depth p = d := by have := L₁.T.depth_eq_succ_of_parent hp1; wr_omega
            have hp2 : L₂.T.parent (e v) = some (e p) := by rw [hpar, hp1]; rfl
            rw [L₂.T.depth_eq_succ_of_parent hp2, ih p hdp]
      have hpw1 : ((L₁.segPath x.1).map e).Pairwise (fun a b => L₂.T.depth a < L₂.T.depth b) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_map] at ha hb
        simp only [List.getElem_map, hdepth_eq]
        induction b with
        | zero => wr_omega
        | succ b' ihb =>
          have hpar_b := L₁.segPath_parent x.2 hb
          have hd_b := L₁.T.depth_eq_succ_of_parent hpar_b
          by_cases hEq : a = b'
          · subst hEq; wr_omega
          · have := ihb (by wr_omega) (by wr_omega); wr_omega
      have hpw2 : (L₂.segPath (eH x).1).Pairwise (fun a b => L₂.T.depth a < L₂.T.depth b) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        induction b with
        | zero => wr_omega
        | succ b' ihb =>
          have hpar_b := L₂.segPath_parent (eH x).2 hb
          have hd_b := L₂.T.depth_eq_succ_of_parent hpar_b
          by_cases hEq : a = b'
          · subst hEq; wr_omega
          · have := ihb (by wr_omega) (by wr_omega); wr_omega
      have huniq : ∀ l₁ l₂ : List U₂,
          l₁.Pairwise (fun a b => L₂.T.depth a < L₂.T.depth b) →
          l₂.Pairwise (fun a b => L₂.T.depth a < L₂.T.depth b) →
          (∀ y, y ∈ l₁ ↔ y ∈ l₂) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hi; cases l₂ with
          | nil => rfl
          | cons y _ => exact absurd ((hi y).mpr List.mem_cons_self) List.not_mem_nil
        | cons a as ihl =>
          intro l₂ hp1 hp2 hi
          cases l₂ with
          | nil => exact absurd ((hi a).mp List.mem_cons_self) List.not_mem_nil
          | cons b bs =>
            have ⟨ha_lt, has⟩ := List.pairwise_cons.mp hp1
            have ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hp2
            have hab : a = b := by
              by_contra hne
              have ha_bs : a ∈ bs := (List.mem_cons.mp ((hi a).mp List.mem_cons_self)).resolve_left hne
              have hb_as : b ∈ as := (List.mem_cons.mp ((hi b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
              have := ha_lt b hb_as; have := hb_lt a ha_bs; wr_omega
            subst hab
            congr 1
            refine ihl bs has hbs fun y => ?_
            constructor
            · intro hy
              have hne : y ≠ a := fun h => by subst h; exact lt_irrefl _ (ha_lt y hy)
              exact (List.mem_cons.mp ((hi y).mp (List.mem_cons_of_mem _ hy))).resolve_left hne
            · intro hy
              have hne : y ≠ a := fun h => by subst h; exact lt_irrefl _ (hb_lt y hy)
              exact (List.mem_cons.mp ((hi y).mpr (List.mem_cons_of_mem _ hy))).resolve_left hne
      exact huniq _ _ hpw2 hpw1 hmem_iff
    rw [hpath, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro u _
    exact hc u

/-- `projectChar` preserves `BKCharIso`! -/
theorem bkCharIso_projectChar {w W : ℕ} (addCost : Bool)
    {q₁ q₂ : BKState w W} {B X' : Finset ℕ} (hX' : X' ⊆ B)
    (hq₁ : q₁.IsValid B.card) (hq₂ : q₂.IsValid B.card)
    (hiso : BKCharIso q₁ q₂) :
    BKCharIso (projectChar w W addCost q₁ B X' hX' hq₁)
              (projectChar w W addCost q₂ B X' hX' hq₂) := by
  by_cases hne : X'.Nonempty
  · simp only [projectChar, hne, ↓reduceDIte]
    obtain ⟨e, hp, ha, hs⟩ := hiso
    refine compress_iso_of_equiv
      (stateTrunkData q₁ hX' hne hq₁) (stateTrunkData q₂ hX' hne hq₂)
      _ _ _ _ _ _ _ _ rfl e hp ?_ ?_
    · intro i; change decodeBnd B (q₂.2.alpha (e i)) ∩ X' = decodeBnd B (q₁.2.alpha i) ∩ X'
      rw [ha i]
    · intro i; rw [ha i, hs i]
  · simp only [projectChar, hne, ↓reduceDIte]
    exact bkCharIso_refl _

/-- **Same-trunk join reduction:** in the 2-child transition of `bkAutomaton w W`, WLOG the two
pre-join states `qyB, qzB` have the exact same `(m, parent, alpha)` as `qB`! -/
theorem bkJoin_iff_same_trunk {w W : ℕ} {B Y Z : Finset ℕ}
    (hY : Y ⊆ B) (hZ : Z ⊆ B)
    {q₁ q₂ qB : BKState w W} (hqB : qB.IsValid B.card) :
    (∃ (qyB qzB : BKState w W) (hqyB : qyB.IsValid B.card) (hqzB : qzB.IsValid B.card),
      BKCharLe q₁ (projectChar w W false qyB B Y hY hqyB) ∧
      BKCharLe q₂ (projectChar w W false qzB B Z hZ hqzB) ∧
      BKJoin w W qyB qzB qB) ↔
    (∃ (seqY seqZ : Fin qB.1.1 → BKTypicalSeq w),
      let qyB : BKState w W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩
      let qzB : BKState w W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
      ∃ (hqyB : qyB.IsValid B.card) (hqzB : qzB.IsValid B.card),
        BKCharLe q₁ (projectChar w W false qyB B Y hY hqyB) ∧
        BKCharLe q₂ (projectChar w W false qzB B Z hZ hqzB) ∧
        ∀ i : Fin qB.1.1,
          (qB.2.seq i).1 ∈ typicalSums (seqY i).1 (seqZ i).1 (w + 1 - (qB.2.alpha i).card)) := by
  constructor
  · rintro ⟨qyB, qzB, hqyB, hqzB, hle1, hle2, e1, e2, hp1, ha1, hp2, ha2, hsum⟩
    let seqY : Fin qB.1.1 → BKTypicalSeq w := fun i => qyB.2.seq (e1.symm i)
    let seqZ : Fin qB.1.1 → BKTypicalSeq w := fun i => qzB.2.seq (e2.symm i)
    let qyB' : BKState w W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩
    let qzB' : BKState w W := ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩
    have hisoY : BKCharIso qyB qyB' := ⟨e1, hp1, ha1, fun i => by simp [qyB', seqY]⟩
    have hisoZ : BKCharIso qzB qzB' := ⟨e2, hp2, ha2, fun i => by simp [qzB', seqZ]⟩
    have hroot_of : ∀ {q : BKState w W}, q.IsValid B.card →
        ∀ hm : 0 < q.1.1, q.2.parent ⟨0, hm⟩ = none := by
      intro q hq hm
      by_cases hb0 : B.card = 0
      · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2; wr_omega
      · have h2 := hq.2; simp only [hb0, ↓reduceDIte] at h2
        exact h2.choose_spec.choose.1
    have hqyB' : qyB'.IsValid B.card :=
      (bkCharIso_isValid_iff hisoY (fun hm => hroot_of hqB hm) (hroot_of hqyB)).mp hqyB
    have hqzB' : qzB'.IsValid B.card :=
      (bkCharIso_isValid_iff hisoZ (fun hm => hroot_of hqB hm) (hroot_of hqzB)).mp hqzB
    refine ⟨seqY, seqZ, hqyB', hqzB', ?_, ?_, hsum⟩
    · exact (bkCharIso_bkCharLe_iff (bkCharIso_refl q₁)
        (bkCharIso_projectChar false hY hqyB hqyB' hisoY)).mp hle1
    · exact (bkCharIso_bkCharLe_iff (bkCharIso_refl q₂)
        (bkCharIso_projectChar false hZ hqzB hqzB' hisoZ)).mp hle2
  · rintro ⟨seqY, seqZ, hqyB, hqzB, hle1, hle2, hsum⟩
    exact ⟨⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqY⟩⟩, ⟨qB.1, ⟨qB.2.parent, qB.2.alpha, seqZ⟩⟩,
      hqyB, hqzB, hle1, hle2, Equiv.refl _, Equiv.refl _,
      fun _ => by simp, fun _ => rfl, fun _ => by simp, fun _ => rfl, hsum⟩

/-- A canonical typical sequence over `{0, …, w + 1}`: nonempty, length `≤ 2 * w + 3`, entries
`≤ w + 1`, and fixed by `typicalSeq`. -/
def IsCanonicalBKSeq (w : ℕ) (s : List ℕ) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 2 * w + 3 ∧ (∀ x ∈ s, x ≤ w + 1) ∧ typicalSeq s = s

private lemma splitAtFirst_append_of_not_mem {v : ℕ} {L R : List ℕ} (hnot : v ∉ L) :
    splitAtFirst v (L ++ v :: R) = (L, R) := by
  induction L with
  | nil => simp [splitAtFirst]
  | cons a as ih =>
    have hne : a ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : v ∉ as := fun h => hnot (List.mem_cons_of_mem _ h)
    simp [splitAtFirst, hne, ih hnot']

private lemma splitAtLast_append_of_not_mem {v : ℕ} {L R : List ℕ} (hnot : v ∉ R) :
    splitAtLast v (L ++ v :: R) = (L, R) := by
  unfold splitAtLast
  have hrev : (L ++ v :: R).reverse = R.reverse ++ v :: L.reverse := by simp [List.reverse_append]
  rw [hrev, splitAtFirst_append_of_not_mem (by simpa using hnot)]
  simp

private lemma seqMin_eq_of_mem_le {a : List ℕ} {m : ℕ} (hm : m ∈ a) (hle : ∀ x ∈ a, m ≤ x) :
    seqMin a = m := by
  have hne : a ≠ [] := List.ne_nil_of_mem hm
  exact le_antisymm (seqMin_le_of_mem hm) (hle _ (seqMin_mem hne))

private lemma seqMax_eq_of_mem_le {a : List ℕ} {M : ℕ} (hM : M ∈ a) (hle : ∀ x ∈ a, x ≤ M) :
    seqMax a = M := by
  have hne : a ≠ [] := List.ne_nil_of_mem hM
  exact le_antisymm (hle _ (seqMax_mem hne)) (le_seqMax_of_mem hM)

private lemma enumLeft_exists_witness (d : ℕ) :
    (∀ m B s, B - m ≤ d → s ∈ enumLeftMin m B →
      ∃ L : List ℕ, (∀ x ∈ L, m < x ∧ x ≤ B) ∧ s = typicalLeftMin L m) ∧
    (∀ b M s, M - b ≤ d → s ∈ enumLeftMax b M →
      ∃ L : List ℕ, (∀ x ∈ L, b ≤ x ∧ x < M) ∧ s = typicalLeftMax L M) := by
  induction d with
  | zero =>
    constructor
    · intro m B s hle hs
      rw [enumLeftMin] at hs
      have hnot : ¬ m < B := by wr_omega
      simp only [hnot, ↓reduceDIte, Finset.mem_singleton] at hs
      exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [hs, typicalLeftMin]⟩
    · intro b M s hle hs
      rw [enumLeftMax] at hs
      have hnot : ¬ b < M := by wr_omega
      simp only [hnot, ↓reduceDIte, Finset.mem_singleton] at hs
      exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [hs, typicalLeftMax]⟩
  | succ d ih =>
    constructor
    · intro m B s hle hs
      rw [enumLeftMin] at hs
      by_cases hlt : m < B
      · simp only [hlt, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion] at hs
        rcases hs with rfl | ⟨M, hM, hs'⟩
        · exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [typicalLeftMin]⟩
        · have hM' := Finset.mem_Icc.mp hM
          have hcond : m + 1 ≤ M ∧ M ≤ B := ⟨by wr_omega, hM'.2⟩
          simp only [hcond, and_self, ↓reduceDIte, Finset.mem_image] at hs'
          rcases hs' with ⟨P, hP, rfl⟩
          obtain ⟨L', hL'_bd, rfl⟩ := ih.2 (m + 1) M P (by wr_omega) hP
          refine ⟨L' ++ [M], ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · have := hL'_bd x hx'; wr_omega
            · simp only [List.mem_singleton] at hx'; wr_omega
          · have hmax : seqMax (L' ++ [M]) = M :=
              seqMax_eq_of_mem_le (by simp) (fun x hx => by
                rcases List.mem_append.mp hx with hx' | hx'
                · have := hL'_bd x hx'; wr_omega
                · simp only [List.mem_singleton] at hx'; wr_omega)
            have hnotM : M ∉ L' := fun h => by have := hL'_bd M h; wr_omega
            have hsp : (splitAtFirst M (L' ++ [M])).1 = L' := by
              simpa using congrArg Prod.fst (splitAtFirst_append_of_not_mem (R := []) hnotM)
            cases hL : L' ++ [M] with
            | nil => simp at hL
            | cons a as =>
              rw [typicalLeftMin.eq_def]
              dsimp only
              rw [← hL]
              have hne : ¬ seqMax (L' ++ [M]) ≤ m := by rw [hmax]; wr_omega
              rw [ite_eq_right hne, hmax, hsp]
      · simp only [hlt, ↓reduceDIte, Finset.mem_singleton] at hs
        exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [hs, typicalLeftMin]⟩
    · intro b M s hle hs
      rw [enumLeftMax] at hs
      by_cases hlt : b < M
      · simp only [hlt, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion] at hs
        rcases hs with rfl | ⟨m, hm, hs'⟩
        · exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [typicalLeftMax]⟩
        · have hm' := Finset.mem_Icc.mp hm
          have hcond : b ≤ m ∧ m ≤ M - 1 := ⟨hm'.1, by wr_omega⟩
          simp only [hcond, and_self, ↓reduceDIte, Finset.mem_image] at hs'
          rcases hs' with ⟨P, hP, rfl⟩
          obtain ⟨L', hL'_bd, rfl⟩ := ih.1 m (M - 1) P (by wr_omega) hP
          refine ⟨L' ++ [m], ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · have := hL'_bd x hx'; wr_omega
            · simp only [List.mem_singleton] at hx'; wr_omega
          · have hmin : seqMin (L' ++ [m]) = m :=
              seqMin_eq_of_mem_le (by simp) (fun x hx => by
                rcases List.mem_append.mp hx with hx' | hx'
                · have := hL'_bd x hx'; wr_omega
                · simp only [List.mem_singleton] at hx'; wr_omega)
            have hnotm : m ∉ L' := fun h => by have := hL'_bd m h; wr_omega
            have hsp : (splitAtFirst m (L' ++ [m])).1 = L' := by
              simpa using congrArg Prod.fst (splitAtFirst_append_of_not_mem (R := []) hnotm)
            cases hL : L' ++ [m] with
            | nil => simp at hL
            | cons a as =>
              rw [typicalLeftMax.eq_def]
              dsimp only
              rw [← hL]
              have hne : ¬ M ≤ seqMin (L' ++ [m]) := by rw [hmin]; wr_omega
              rw [ite_eq_right hne, hmin, hsp]
      · simp only [hlt, ↓reduceDIte, Finset.mem_singleton] at hs
        exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [hs, typicalLeftMax]⟩

/-- Every element of `allTypicalSeqs k` is `typicalSeq a` for a nonempty `a` bounded by `k`. -/
theorem exists_witness_of_mem_allTypicalSeqs {k : ℕ} {s : List ℕ} (hs : s ∈ allTypicalSeqs k) :
    ∃ a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, x ≤ k) ∧ s = typicalSeq a := by
  rw [allTypicalSeqs] at hs
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_Icc, Finset.mem_product] at hs
  rcases hs with ⟨m, hm, rfl⟩ | ⟨m, hm, M, hM, hcases⟩
  · refine ⟨[m], List.cons_ne_nil _ _, fun x hx => by simp at hx; wr_omega, ?_⟩
    simp [typicalSeq, seqMin, seqMax]
  · have hlt : m < M := by wr_omega
    have hM_le : M ≤ k := hM.2
    rcases hcases with ((⟨⟨p1, p2⟩, ⟨hp1, ⟨q2, hq2, rfl⟩⟩, rfl⟩ |
        ⟨⟨p1, p2⟩, ⟨hp1, ⟨q2, hq2, rfl⟩⟩, rfl⟩) |
        ⟨⟨p1, p2⟩, ⟨hp1, ⟨q2, hq2, rfl⟩⟩, rfl⟩) |
        ⟨⟨p1, p2⟩, ⟨hp1, ⟨q2, hq2, rfl⟩⟩, rfl⟩
    · -- `Lmin ++ Rmax`
      obtain ⟨L1, hL1, rfl⟩ := (enumLeft_exists_witness (M - 1 - m)).1 m (M - 1) p1 le_rfl hp1
      obtain ⟨L2, hL2, rfl⟩ := (enumLeft_exists_witness (M - (m + 1))).2 (m + 1) M q2 le_rfl hq2
      let a := L1 ++ [m, M] ++ L2.reverse
      have ha_ne : a ≠ [] := by simp [a]
      have ha_bd : ∀ x ∈ a, x ≤ k := by
        intro x hx
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx
        · have := hL1 x hx; wr_omega
        · wr_omega
        · wr_omega
        · have := hL2 x hx; wr_omega
      refine ⟨a, ha_ne, ha_bd, ?_⟩
      have hmin : seqMin a = m := seqMin_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hmax : seqMax a = M := seqMax_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hfm : (splitAtFirst m a).1 = L1 := by
        have h1 : a = L1 ++ m :: (M :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (fun h => by have := hL1 m h; wr_omega)]
      have hfM : (splitAtFirst M a).1 = L1 ++ [m] := by
        have h1 : a = (L1 ++ [m]) ++ M :: L2.reverse := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (by
          intro h; rcases List.mem_append.mp h with h | h
          · have := hL1 M h; wr_omega
          · simp at h; wr_omega)]
      have hlm : (splitAtLast m a).2 = M :: L2.reverse := by
        have h1 : a = L1 ++ m :: (M :: L2.reverse) := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (by
          intro h; rcases List.mem_cons.mp h with h | h
          · wr_omega
          · have := hL2 m (List.mem_reverse.mp h); wr_omega)]
      have hlM : (splitAtLast M a).2 = L2.reverse := by
        have h1 : a = (L1 ++ [m]) ++ M :: L2.reverse := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (fun h => by have := hL2 M (List.mem_reverse.mp h); wr_omega)]
      cases ha : a with
      | nil => exact absurd ha ha_ne
      | cons x xs =>
        rw [typicalSeq.eq_def]; dsimp only; rw [← ha]
        rw [hmin, hmax, ite_eq_right (by wr_omega), hfm, hfM, hlm, hlM,
          ite_eq_left (by simp), ite_eq_left (by simp)]
        simp [typicalRightMax]
    · -- `Lmax ++ Rmin`
      obtain ⟨L1, hL1, rfl⟩ := (enumLeft_exists_witness (M - (m + 1))).2 (m + 1) M p1 le_rfl hp1
      obtain ⟨L2, hL2, rfl⟩ := (enumLeft_exists_witness (M - 1 - m)).1 m (M - 1) q2 le_rfl hq2
      let a := L1 ++ [M, m] ++ L2.reverse
      have ha_ne : a ≠ [] := by simp [a]
      have ha_bd : ∀ x ∈ a, x ≤ k := by
        intro x hx
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; have := hL2 x hx] <;> wr_omega
      refine ⟨a, ha_ne, ha_bd, ?_⟩
      have hmin : seqMin a = m := seqMin_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hmax : seqMax a = M := seqMax_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hfm : (splitAtFirst m a).1 = L1 ++ [M] := by
        have h1 : a = (L1 ++ [M]) ++ m :: L2.reverse := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (by
          intro h; rcases List.mem_append.mp h with h | h
          · have := hL1 m h; wr_omega
          · simp at h; wr_omega)]
      have hfM : (splitAtFirst M a).1 = L1 := by
        have h1 : a = L1 ++ M :: (m :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (fun h => by have := hL1 M h; wr_omega)]
      have hlm : (splitAtLast m a).2 = L2.reverse := by
        have h1 : a = (L1 ++ [M]) ++ m :: L2.reverse := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (fun h => by have := hL2 m (List.mem_reverse.mp h); wr_omega)]
      have hlM : (splitAtLast M a).2 = m :: L2.reverse := by
        have h1 : a = L1 ++ M :: (m :: L2.reverse) := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (by
          intro h; rcases List.mem_cons.mp h with h | h
          · wr_omega
          · have := hL2 M (List.mem_reverse.mp h); wr_omega)]
      cases ha : a with
      | nil => exact absurd ha ha_ne
      | cons x xs =>
        rw [typicalSeq.eq_def]; dsimp only; rw [← ha]
        rw [hmin, hmax, ite_eq_right (by wr_omega), hfm, hfM, hlm, hlM,
          ite_eq_right (by simp), ite_eq_left (by simp)]
        simp [typicalRightMin]
    · -- `Lmin ++ [M] ++ Rmin`
      obtain ⟨L1, hL1, rfl⟩ := (enumLeft_exists_witness (M - 1 - m)).1 m (M - 1) p1 le_rfl hp1
      obtain ⟨L2, hL2, rfl⟩ := (enumLeft_exists_witness (M - 1 - m)).1 m (M - 1) q2 le_rfl hq2
      let a := L1 ++ [m, M, m] ++ L2.reverse
      have ha_ne : a ≠ [] := by simp [a]
      have ha_bd : ∀ x ∈ a, x ≤ k := by
        intro x hx
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega
      refine ⟨a, ha_ne, ha_bd, ?_⟩
      have hmin : seqMin a = m := seqMin_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hmax : seqMax a = M := seqMax_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hfm : (splitAtFirst m a).1 = L1 := by
        have h1 : a = L1 ++ m :: (M :: m :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (fun h => by have := hL1 m h; wr_omega)]
      have hfM : (splitAtFirst M a).1 = L1 ++ [m] := by
        have h1 : a = (L1 ++ [m]) ++ M :: (m :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (by
          intro h; rcases List.mem_append.mp h with h | h
          · have := hL1 M h; wr_omega
          · simp at h; wr_omega)]
      have hlm : (splitAtLast m a).2 = L2.reverse := by
        have h1 : a = (L1 ++ [m, M]) ++ m :: L2.reverse := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (fun h => by have := hL2 m (List.mem_reverse.mp h); wr_omega)]
      have hlM : (splitAtLast M a).2 = m :: L2.reverse := by
        have h1 : a = (L1 ++ [m]) ++ M :: (m :: L2.reverse) := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (by
          intro h; rcases List.mem_cons.mp h with h | h
          · wr_omega
          · have := hL2 M (List.mem_reverse.mp h); wr_omega)]
      cases ha : a with
      | nil => exact absurd ha ha_ne
      | cons x xs =>
        rw [typicalSeq.eq_def]; dsimp only; rw [← ha]
        rw [hmin, hmax, ite_eq_right (by wr_omega), hfm, hfM, hlm, hlM,
          ite_eq_left (by simp), ite_eq_right (by simp)]
        simp [typicalRightMin]
    · -- `Lmax ++ [m] ++ Rmax`
      obtain ⟨L1, hL1, rfl⟩ := (enumLeft_exists_witness (M - (m + 1))).2 (m + 1) M p1 le_rfl hp1
      obtain ⟨L2, hL2, rfl⟩ := (enumLeft_exists_witness (M - (m + 1))).2 (m + 1) M q2 le_rfl hq2
      let a := L1 ++ [M, m, M] ++ L2.reverse
      have ha_ne : a ≠ [] := by simp [a]
      have ha_bd : ∀ x ∈ a, x ≤ k := by
        intro x hx
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega
      refine ⟨a, ha_ne, ha_bd, ?_⟩
      have hmin : seqMin a = m := seqMin_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hmax : seqMax a = M := seqMax_eq_of_mem_le (by simp [a]) (fun x hx => by
        simp only [a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
        rcases hx with (hx | rfl | rfl | rfl) | hx <;> [have := hL1 x hx; skip; skip; skip; have := hL2 x hx] <;> wr_omega)
      have hfm : (splitAtFirst m a).1 = L1 ++ [M] := by
        have h1 : a = (L1 ++ [M]) ++ m :: (M :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (by
          intro h; rcases List.mem_append.mp h with h | h
          · have := hL1 m h; wr_omega
          · simp at h; wr_omega)]
      have hfM : (splitAtFirst M a).1 = L1 := by
        have h1 : a = L1 ++ M :: (m :: M :: L2.reverse) := by simp [a]
        rw [h1, splitAtFirst_append_of_not_mem (fun h => by have := hL1 M h; wr_omega)]
      have hlm : (splitAtLast m a).2 = M :: L2.reverse := by
        have h1 : a = (L1 ++ [M]) ++ m :: (M :: L2.reverse) := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (by
          intro h; rcases List.mem_cons.mp h with h | h
          · wr_omega
          · have := hL2 m (List.mem_reverse.mp h); wr_omega)]
      have hlM : (splitAtLast M a).2 = L2.reverse := by
        have h1 : a = (L1 ++ [M, m]) ++ M :: L2.reverse := by simp [a]
        rw [h1, splitAtLast_append_of_not_mem (fun h => by have := hL2 M (List.mem_reverse.mp h); wr_omega)]
      cases ha : a with
      | nil => exact absurd ha ha_ne
      | cons x xs =>
        rw [typicalSeq.eq_def]; dsimp only; rw [← ha]
        rw [hmin, hmax, ite_eq_right (by wr_omega), hfm, hfM, hlm, hlM,
          ite_eq_right (by simp), ite_eq_right (by simp)]
        simp [typicalRightMax]

/-- **Exact runtime characterization of `allTypicalSeqs k`:** a list `s` belongs to `allTypicalSeqs k`
iff `1 ≤ s.length ≤ 2 * k + 1`, all entries are `≤ k`, and `typicalSeq s = s`. -/
theorem mem_allTypicalSeqs_iff {k : ℕ} {s : List ℕ} :
    s ∈ allTypicalSeqs k ↔
      1 ≤ s.length ∧ s.length ≤ 2 * k + 1 ∧ (∀ x ∈ s, x ≤ k) ∧ typicalSeq s = s := by
  constructor
  · intro hs
    obtain ⟨a, ha_ne, ha_bd, rfl⟩ := exists_witness_of_mem_allTypicalSeqs hs
    exact ⟨List.length_pos_of_ne_nil (typicalSeq_ne_nil_of_ne_nil ha_ne),
      typicalSeq_length_le ha_bd,
      fun x hx => ha_bd x ((typicalSeq_spec a).2.2.1 x hx),
      typicalSeq_eq_self_of_isTypical (isTypical_typicalSeq a)⟩
  · rintro ⟨hlen, _, hbd, hfix⟩
    exact mem_allTypicalSeqs_of_isTypical (List.ne_nil_of_length_pos (by wr_omega))
      (hfix ▸ isTypical_typicalSeq s) hbd

/-- Corollary for `BKTypicalSeq w = {s // s ∈ allTypicalSeqs (w + 1)}`. -/
theorem mem_bkTypicalSeq_iff {w : ℕ} {s : List ℕ} :
    s ∈ allTypicalSeqs (w + 1) ↔ IsCanonicalBKSeq w s := by
  rw [mem_allTypicalSeqs_iff, IsCanonicalBKSeq]
  constructor <;> (rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by wr_omega, h3, h4⟩)

end BKCharIsoTheory

/-! ## Section 2: Fixed-Stride Flat Encoding of `BKState w W` -/

section BKFlatEncoding

/-- Number of words per trunk node record:
`[par, alpha[0..W], seqLen, seq[0..2*w+2]]` (`1 + (W + 1) + 1 + (2 * w + 3) = W + 2 * w + 6`). -/
def bkNodeWords (w W : ℕ) : ℕ :=
  W + 2 * w + 6

/-- Total words per flat-encoded `BKState w W`:
`[m, node_0, …, node_{bkMaxNodes W - 1}]`. -/
def bkStateWords (w W : ℕ) : ℕ :=
  1 + bkMaxNodes W * bkNodeWords w W

/-- Encode a single node record `(par, alpha, seq)` into `bkNodeWords w W` words. -/
def encodeBKNode (w W : ℕ) (par : Option ℕ) (alpha : Finset (Fin (W + 1))) (seq : List ℕ) :
    List ℕ :=
  [match par with | none => 0 | some p => p + 1] ++
  (List.finRange (W + 1)).map (fun k => if k ∈ alpha then 1 else 0) ++
  [seq.length] ++
  (List.range (2 * w + 3)).map (fun j => seq.getD j 0)

lemma encodeBKNode_length (w W : ℕ) (par : Option ℕ) (alpha : Finset (Fin (W + 1))) (seq : List ℕ) :
    (encodeBKNode w W par alpha seq).length = bkNodeWords w W := by
  simp [encodeBKNode, bkNodeWords]; wr_omega

/-- Zero-padded node record for unused node indices `i ≥ m`. -/
def zeroBKNode (w W : ℕ) : List ℕ :=
  List.replicate (bkNodeWords w W) 0

/-- Flat fixed-stride encoding of a `BKState w W` into `bkStateWords w W` words. -/
def encodeBKState (w W : ℕ) (q : BKState w W) : List ℕ :=
  [q.1.1] ++
  (List.range (bkMaxNodes W)).flatMap fun i =>
    if hi : i < q.1.1 then
      encodeBKNode w W ((q.2.parent ⟨i, hi⟩).map Fin.val) (q.2.alpha ⟨i, hi⟩) (q.2.seq ⟨i, hi⟩).1
    else
      zeroBKNode w W

lemma encodeBKState_length (w W : ℕ) (q : BKState w W) :
    (encodeBKState w W q).length = bkStateWords w W := by
  have hfm : ∀ (l : List ℕ) (f : ℕ → List ℕ) (k : ℕ),
      (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
    intro l f k h
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      ring
  unfold encodeBKState bkStateWords
  rw [List.length_append, List.length_singleton, hfm _ _ (bkNodeWords w W)]
  · simp
  · intro i _
    split_ifs
    · exact encodeBKNode_length _ _ _ _ _
    · simp [zeroBKNode]

private lemma flatMap_range_getElem {k : ℕ} (f : ℕ → List ℕ) (hf : ∀ i, (f i).length = k) :
    ∀ (n i r : ℕ) (hi : i < n) (hr : r < k),
      ((List.range n).flatMap f)[i * k + r]'(by
        have hlen : ((List.range n).flatMap f).length = n * k := by
          clear hi hr
          induction n with
          | zero => simp
          | succ n' ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ih, hf n']
            ring
        rw [hlen]
        have : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) = (f i)[r]'(by rw [hf]; exact hr) := by
  intro n
  induction n with
  | zero => intro _ _ hi; wr_omega
  | succ n' ih =>
    intro i r hi hr
    have hlen_prev : ((List.range n').flatMap f).length = n' * k := by
      clear ih hi hr
      induction n' with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ihm, hf m]
        ring
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hlt : i < n'
    · have hidx : i * k + r < ((List.range n').flatMap f).length := by
        rw [hlen_prev]
        have : (i + 1) * k ≤ n' * k := Nat.mul_le_mul_right k (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      rw [List.getElem_append_left hidx]
      exact ih i r hlt hr
    · have heq : i = n' := by wr_omega
      subst heq
      have hge : ((List.range i).flatMap f).length ≤ i * k + r := by rw [hlen_prev]; wr_omega
      rw [List.getElem_append_right hge]
      have hsub : i * k + r - ((List.range i).flatMap f).length = r := by rw [hlen_prev]; wr_omega
      simp only [hsub]

lemma encodeBKState_getElem_zero (w W : ℕ) (q : BKState w W) :
    (encodeBKState w W q)[0]'(by rw [encodeBKState_length]; unfold bkStateWords; wr_omega) = q.1.1 := rfl

lemma encodeBKState_getElem_node (w W : ℕ) (q : BKState w W) {i r : ℕ}
    (hi : i < q.1.1) (hr : r < bkNodeWords w W) :
    (encodeBKState w W q)[1 + i * bkNodeWords w W + r]'(by
      rw [encodeBKState_length]; unfold bkStateWords
      have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
      have : (i + 1) * bkNodeWords w W ≤ bkMaxNodes W * bkNodeWords w W :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    (encodeBKNode w W ((q.2.parent ⟨i, hi⟩).map Fin.val) (q.2.alpha ⟨i, hi⟩) (q.2.seq ⟨i, hi⟩).1)[r]'(by
      rw [encodeBKNode_length]; exact hr) := by
  have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
  simp only [encodeBKState]
  rw [List.getElem_append_right (by simp; wr_omega)]
  have hsub : 1 + i * bkNodeWords w W + r - [q.1.1].length = i * bkNodeWords w W + r := by simp; wr_omega
  simp only [hsub]
  have hf : ∀ j : ℕ, (if hj : j < q.1.1 then
      encodeBKNode w W ((q.2.parent ⟨j, hj⟩).map Fin.val) (q.2.alpha ⟨j, hj⟩) (q.2.seq ⟨j, hj⟩).1
    else zeroBKNode w W).length = bkNodeWords w W := by
    intro j; split_ifs
    · exact encodeBKNode_length _ _ _ _ _
    · simp [zeroBKNode]
  have h := flatMap_range_getElem _ hf (bkMaxNodes W) i r hiM hr
  simpa [hi] using h

lemma encodeBKState_getElem_par (w W : ℕ) (q : BKState w W) {i : ℕ} (hi : i < q.1.1) :
    (encodeBKState w W q)[1 + i * bkNodeWords w W]'(by
      rw [encodeBKState_length]; unfold bkStateWords bkNodeWords
      have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
      have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    match q.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
  have h := encodeBKState_getElem_node w W q hi (r := 0) (by unfold bkNodeWords; wr_omega)
  simp only [Nat.add_zero] at h
  rw [h]; simp only [encodeBKNode]
  cases q.2.parent ⟨i, hi⟩ <;> rfl

lemma encodeBKState_getElem_alpha (w W : ℕ) (q : BKState w W) {i k : ℕ}
    (hi : i < q.1.1) (hk : k < W + 1) :
    (encodeBKState w W q)[1 + i * bkNodeWords w W + 1 + k]'(by
      rw [encodeBKState_length]; unfold bkStateWords bkNodeWords
      have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
      have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    if ⟨k, hk⟩ ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0 := by
  have h := encodeBKState_getElem_node w W q hi (r := 1 + k) (by unfold bkNodeWords; wr_omega)
  have hidx : 1 + i * bkNodeWords w W + 1 + k = 1 + i * bkNodeWords w W + (1 + k) := by wr_omega
  simp only [hidx]
  rw [h]; simp only [encodeBKNode]
  rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
    List.getElem_append_right (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange]
  rfl

lemma encodeBKState_getElem_seqLen (w W : ℕ) (q : BKState w W) {i : ℕ} (hi : i < q.1.1) :
    (encodeBKState w W q)[1 + i * bkNodeWords w W + W + 2]'(by
      rw [encodeBKState_length]; unfold bkStateWords bkNodeWords
      have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
      have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    (q.2.seq ⟨i, hi⟩).1.length := by
  have h := encodeBKState_getElem_node w W q hi (r := W + 2) (by unfold bkNodeWords; wr_omega)
  have hidx : 1 + i * bkNodeWords w W + W + 2 = 1 + i * bkNodeWords w W + (W + 2) := by wr_omega
  simp only [hidx]
  rw [h]; simp only [encodeBKNode]
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
  simp

lemma encodeBKState_getElem_seq (w W : ℕ) (q : BKState w W) {i j : ℕ}
    (hi : i < q.1.1) (hj : j < 2 * w + 3) :
    (encodeBKState w W q)[1 + i * bkNodeWords w W + W + 3 + j]'(by
      rw [encodeBKState_length]; unfold bkStateWords bkNodeWords
      have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
      have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
        Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    (q.2.seq ⟨i, hi⟩).1.getD j 0 := by
  have h := encodeBKState_getElem_node w W q hi (r := W + 3 + j) (by unfold bkNodeWords; wr_omega)
  have hidx : 1 + i * bkNodeWords w W + W + 3 + j = 1 + i * bkNodeWords w W + (W + 3 + j) := by wr_omega
  simp only [hidx]
  rw [h]; simp only [encodeBKNode]
  rw [List.getElem_append_right (by simp)]
  simp

lemma encodeBKState_slice_seq (w W : ℕ) (q : BKState w W) {i : ℕ} (hi : i < q.1.1) :
    ((encodeBKState w W q).drop (1 + i * bkNodeWords w W + W + 3)).take (q.2.seq ⟨i, hi⟩).1.length =
      (q.2.seq ⟨i, hi⟩).1 := by
  have hseq := mem_bkTypicalSeq_iff.mp (q.2.seq ⟨i, hi⟩).2
  have hlen : (((encodeBKState w W q).drop (1 + i * bkNodeWords w W + W + 3)).take
      (q.2.seq ⟨i, hi⟩).1.length).length = (q.2.seq ⟨i, hi⟩).1.length := by
    rw [List.length_take, List.length_drop, encodeBKState_length]
    unfold bkStateWords bkNodeWords
    have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
    have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact Nat.min_eq_left (by have := hseq.2.1; wr_omega)
  apply List.ext_getElem hlen
  intro j hj1 hj2
  rw [List.getElem_take, List.getElem_drop]
  have h := encodeBKState_getElem_seq w W q hi (j := j) (by have := hseq.2.1; wr_omega)
  rw [List.getD_eq_getElem _ _ hj2] at h
  exact h

theorem encodeBKState_injective (w W : ℕ) : Function.Injective (encodeBKState w W) := by
  intro q₁ q₂ heq
  have hm : q₁.1.1 = q₂.1.1 := by
    have h0 := congrArg (fun l => l.getD 0 0) heq
    have h1 : (encodeBKState w W q₁).getD 0 0 = q₁.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; unfold bkStateWords; wr_omega)]
      exact encodeBKState_getElem_zero w W q₁
    have h2 : (encodeBKState w W q₂).getD 0 0 = q₂.1.1 := by
      rw [List.getD_eq_getElem _ _ (by rw [encodeBKState_length]; unfold bkStateWords; wr_omega)]
      exact encodeBKState_getElem_zero w W q₂
    wr_omega
  rcases q₁ with ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩
  rcases q₂ with ⟨⟨m₂, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩
  simp only at hm; subst hm
  congr 1; congr 1
  · funext ⟨i, hi⟩
    have hp := congrArg (fun l => l.getD (1 + i * bkNodeWords w W) 0) heq
    have h1 : (encodeBKState w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩).getD (1 + i * bkNodeWords w W) 0 =
        match p₁ ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
      rw [List.getD_eq_getElem]
      have hpar := encodeBKState_getElem_par w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩ hi
      cases hp1 : p₁ ⟨i, hi⟩ <;> simp only [hp1] at hpar ⊢ <;> exact hpar
    have h2 : (encodeBKState w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩).getD (1 + i * bkNodeWords w W) 0 =
        match p₂ ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1 := by
      rw [List.getD_eq_getElem]
      have hpar := encodeBKState_getElem_par w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩ hi
      cases hp2 : p₂ ⟨i, hi⟩ <;> simp only [hp2] at hpar ⊢ <;> exact hpar
    rw [h1, h2] at hp
    cases hp1 : p₁ ⟨i, hi⟩ with
    | none =>
      cases hp2 : p₂ ⟨i, hi⟩ with
      | none => rfl
      | some p => simp [hp1, hp2] at hp
    | some x =>
      cases hp2 : p₂ ⟨i, hi⟩ with
      | none => simp [hp1, hp2] at hp
      | some y =>
        simp only [hp1, hp2, Nat.add_right_cancel_iff] at hp
        exact congrArg some (Fin.ext hp)
  · funext ⟨i, hi⟩
    ext ⟨k, hk⟩
    have ha := congrArg (fun l => l.getD (1 + i * bkNodeWords w W + 1 + k) 0) heq
    have h1 : (encodeBKState w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩).getD (1 + i * bkNodeWords w W + 1 + k) 0 =
        if ⟨k, hk⟩ ∈ a₁ ⟨i, hi⟩ then 1 else 0 := by
      rw [List.getD_eq_getElem]
      exact encodeBKState_getElem_alpha w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩ hi hk
    have h2 : (encodeBKState w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩).getD (1 + i * bkNodeWords w W + 1 + k) 0 =
        if ⟨k, hk⟩ ∈ a₂ ⟨i, hi⟩ then 1 else 0 := by
      rw [List.getD_eq_getElem]
      exact encodeBKState_getElem_alpha w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩ hi hk
    rw [h1, h2] at ha
    by_cases h1m : (⟨k, hk⟩ : Fin (W + 1)) ∈ a₁ ⟨i, hi⟩ <;>
      by_cases h2m : (⟨k, hk⟩ : Fin (W + 1)) ∈ a₂ ⟨i, hi⟩ <;> simp [h1m, h2m] at ha ⊢
  · funext ⟨i, hi⟩
    apply Subtype.ext
    have hl := congrArg (fun l => l.getD (1 + i * bkNodeWords w W + W + 2) 0) heq
    have hl1 : (encodeBKState w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩).getD (1 + i * bkNodeWords w W + W + 2) 0 =
        (s₁ ⟨i, hi⟩).1.length := by
      rw [List.getD_eq_getElem]
      exact encodeBKState_getElem_seqLen w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩ hi
    have hl2 : (encodeBKState w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩).getD (1 + i * bkNodeWords w W + W + 2) 0 =
        (s₂ ⟨i, hi⟩).1.length := by
      rw [List.getD_eq_getElem]
      exact encodeBKState_getElem_seqLen w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩ hi
    rw [hl1, hl2] at hl
    have hs1 := encodeBKState_slice_seq w W ⟨⟨m₁, hm₁⟩, ⟨p₁, a₁, s₁⟩⟩ hi
    have hs2 := encodeBKState_slice_seq w W ⟨⟨m₁, hm₂⟩, ⟨p₂, a₂, s₂⟩⟩ hi
    dsimp only at hs1 hs2
    rw [← hs1, ← hs2, heq, hl]

end BKFlatEncoding

/-! ## Section 3: Algorithmic Characterizations and Computable Projection Model -/

section BKAlgorithmicMath

/-- Pigeonhole bound for parent-walk reachability: any walk in `Fin m` reaching `some a` from
`some u` can be shortened to strictly fewer than `m` steps. -/
theorem parentStep_iterate_lt_m {m : ℕ} (par : Fin m → Option (Fin m)) (u a : Fin m) :
    (∃ k : ℕ, (parentStep par)^[k] (some u) = some a) ↔
      (∃ k < m, (parentStep par)^[k] (some u) = some a) := by
  classical
  constructor
  · intro hex
    let k := Nat.find hex
    have hk : (parentStep par)^[k] (some u) = some a := Nat.find_spec hex
    refine ⟨k, ?_, hk⟩
    by_contra hge
    have hmk : m ≤ k := Nat.le_of_not_lt hge
    have hsome : ∀ j ≤ k, ∃ v : Fin m, (parentStep par)^[j] (some u) = some v := by
      intro j hj
      cases hv : (parentStep par)^[j] (some u) with
      | some v => exact ⟨v, rfl⟩
      | none =>
        exfalso
        have hadd : (k - j) + j = k := by wr_omega
        have hcomp : (parentStep par)^[k] (some u) = (parentStep par)^[k - j] ((parentStep par)^[j] (some u)) := by
          rw [← Function.iterate_add_apply, hadd]
        rw [hv, parentStep_iterate_none] at hcomp
        rw [hcomp] at hk; cases hk
    let f : Fin (m + 1) → Fin m := fun j => (hsome j.1 (by wr_omega)).choose
    have hf : ∀ j : Fin (m + 1), (parentStep par)^[j.1] (some u) = some (f j) :=
      fun j => (hsome j.1 (by wr_omega)).choose_spec
    have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
    obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ i j : Fin (m + 1), i.1 < j.1 ∧ f i = f j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨j₁, j₂, hlt, heq⟩
      · exact ⟨j₂, j₁, hgt, heq.symm⟩
    obtain ⟨i, j, hij, hfij⟩ := hpair
    have hk' : (parentStep par)^[k - j.1 + i.1] (some u) = some a := by
      rw [Function.iterate_add_apply, hf i, hfij, ← hf j, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by wr_omega)]
      exact hk
    exact Nat.find_min hex (show k - j.1 + i.1 < k by wr_omega) hk'
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩

/-- Exact finite-walk characterization of `IsRootedParent`. -/
theorem isRootedParent_walk_iff {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m)) :
    IsRootedParent hm par ↔
      par ⟨0, hm⟩ = none ∧ ∀ u : Fin m, ∃ k < m, (parentStep par)^[k] (some u) = some ⟨0, hm⟩ := by
  constructor
  · rintro ⟨h0, hreach⟩
    exact ⟨h0, fun u => (parentStep_iterate_lt_m par u ⟨0, hm⟩).mp (hreach u)⟩
  · rintro ⟨h0, hreach⟩
    exact ⟨h0, fun u => (parentStep_iterate_lt_m par u ⟨0, hm⟩).mpr (hreach u)⟩

/-- Exact finite-walk characterization of `Ancestor` in `rootedTreeOfParent`. -/
theorem ancestor_walk_iff {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m))
    (hpar : IsRootedParent hm par) (a u : Fin m) :
    (rootedTreeOfParent hm par hpar).Ancestor a u ↔
      ∃ k < m, (parentStep par)^[k] (some u) = some a :=
  parentStep_iterate_lt_m par u a

/-- Parent-convexity equivalence: given a top node `t` (ancestor of all `u` satisfying `P`),
full ancestor-path convexity holds iff `P` is closed upward under `parent` below `t`. -/
theorem parent_convex_iff {m : ℕ} (hm : 0 < m) (par : Fin m → Option (Fin m))
    (hpar : IsRootedParent hm par) (P : Fin m → Prop) (t : Fin m)
    (ht : P t) (htop : ∀ u, P u → (rootedTreeOfParent hm par hpar).Ancestor t u) :
    (∀ a b c, (rootedTreeOfParent hm par hpar).Ancestor a b →
        (rootedTreeOfParent hm par hpar).Ancestor b c → P a → P c → P b) ↔
      (∀ u p, u ≠ t → par u = some p → P u → P p) := by
  let T := rootedTreeOfParent hm par hpar
  constructor
  · intro hconv u p hne hp hu
    have htu : T.Ancestor t u := htop u hu
    have htp : T.Ancestor t p := T.ancestor_parent_of_ne htu hne.symm hp
    exact hconv t p u htp (T.ancestor_of_parent hp) ht hu
  · intro hup a b c hab hbc ha hc
    obtain ⟨k, hk⟩ := hbc
    induction k generalizing c with
    | zero =>
      have hcb : c = b := Option.some.inj hk
      exact hcb ▸ hc
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      change (parentStep par)^[k] (par c) = some b at hk
      cases hpc : par c with
      | none => rw [hpc, parentStep_iterate_none] at hk; cases hk
      | some p =>
        rw [hpc] at hk
        have hbp : T.Ancestor b p := ⟨k, hk⟩
        have hta : T.Ancestor t a := htop a ha
        have htp : T.Ancestor t p := T.ancestor_trans (T.ancestor_trans hta hab) hbp
        have hcne : c ≠ t := by
          intro hct
          subst hct
          have hd1 := T.depth_le_of_ancestor htp
          have hd2 := T.depth_eq_succ_of_parent hpc
          wr_omega
        exact ih p (hup c p hcne hpc hc) hk

/-- In a valid `BKState` (`b > 0`), `u` is the unique top node of boundary index `k < b` iff
`k ∈ α(u)` and `k ∉ α(parent u)` (when `parent u = some p`). -/
theorem isTopNode_iff_parent_not_mem {w W b : ℕ} {q : BKState w W}
    (hq : q.IsValid b) (hb : b ≠ 0) {k : Fin b} (u : Fin q.1.1) :
    (⟨k.1, by have := hq.1; wr_omega⟩ ∈ q.2.alpha u ∧
      ∀ p, q.2.parent u = some p → ⟨k.1, by have := hq.1; wr_omega⟩ ∉ q.2.alpha p) ↔
    (⟨k.1, by have := hq.1; wr_omega⟩ ∈ q.2.alpha u ∧
      ∀ v, ⟨k.1, by have := hq.1; wr_omega⟩ ∈ q.2.alpha v →
        ∀ (hm : 0 < q.1.1) (hpar : IsRootedParent hm q.2.parent),
          (rootedTreeOfParent hm q.2.parent hpar).Ancestor u v) := by
  have hq2 := hq.2
  simp only [hb, ↓reduceDIte] at hq2
  obtain ⟨hm, hpar, _, htop, hconv⟩ := hq2
  let kW : Fin (W + 1) := ⟨k.1, by have := hq.1; wr_omega⟩
  obtain ⟨t, ht_mem, ht_anc⟩ := htop k
  constructor
  · rintro ⟨hu_mem, hnotp⟩
    have hut : u = t := by
      by_contra hne
      have htu := ht_anc u hu_mem
      cases hp : q.2.parent u with
      | none =>
        have hu0 : u = ⟨0, hm⟩ := hpar.eq_zero_of_parent_none u hp
        have hd := (rootedTreeOfParent hm q.2.parent hpar).depth_le_of_ancestor htu
        have hd0 : (rootedTreeOfParent hm q.2.parent hpar).depth ⟨0, hm⟩ = 0 :=
          (rootedTreeOfParent hm q.2.parent hpar).depth_root
        have hdeq : (rootedTreeOfParent hm q.2.parent hpar).depth t =
            (rootedTreeOfParent hm q.2.parent hpar).depth u := by
          rw [hu0, hd0] at hd ⊢; wr_omega
        exact hne ((rootedTreeOfParent hm q.2.parent hpar).eq_of_ancestor_of_depth_eq htu hdeq).symm
      | some p =>
        have htp := (rootedTreeOfParent hm q.2.parent hpar).ancestor_parent_of_ne htu (Ne.symm hne) hp
        exact hnotp p hp (hconv k t p u htp
          ((rootedTreeOfParent hm q.2.parent hpar).ancestor_of_parent hp) ht_mem hu_mem)
    subst hut
    exact ⟨hu_mem, fun v hv _ _ => ht_anc v hv⟩
  · rintro ⟨hu_mem, hu_anc⟩
    refine ⟨hu_mem, fun p hp hpmem => ?_⟩
    have hup := hu_anc p hpmem hm hpar
    have hd1 := (rootedTreeOfParent hm q.2.parent hpar).depth_le_of_ancestor hup
    have hd2 := (rootedTreeOfParent hm q.2.parent hpar).depth_eq_succ_of_parent hp
    wr_omega

/-- Deterministic ordering of `L.segHeads` with `L.trunkRoot` at index `0` and all remaining
segment heads in ascending `Fin` order. -/
noncomputable def orderedSegHeads {m : ℕ} (L : LabeledTrunkData (Fin m)) : List (Fin m) := by
  classical
  exact L.trunkRoot :: (List.finRange m).filter (fun u => decide (u ∈ L.segHeads ∧ u ≠ L.trunkRoot))

lemma orderedSegHeads_nodup {m : ℕ} (L : LabeledTrunkData (Fin m)) :
    (orderedSegHeads L).Nodup := by
  classical
  simp only [orderedSegHeads, List.nodup_cons, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun h => h.2 rfl, (List.nodup_finRange m).filter _⟩

lemma mem_orderedSegHeads_iff {m : ℕ} (L : LabeledTrunkData (Fin m)) (u : Fin m) :
    u ∈ orderedSegHeads L ↔ u ∈ L.segHeads := by
  classical
  simp only [orderedSegHeads, List.mem_cons, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨hu, _⟩)
    · exact L.trunkRoot_mem_segHeads
    · exact hu
  · intro hu
    by_cases h : u = L.trunkRoot
    · exact Or.inl h
    · exact Or.inr ⟨hu, h⟩

lemma orderedSegHeads_length {m : ℕ} (L : LabeledTrunkData (Fin m)) :
    (orderedSegHeads L).length = L.segHeads.card := by
  classical
  have htoFinset : (orderedSegHeads L).toFinset = L.segHeads := by
    ext u; simp [mem_orderedSegHeads_iff]
  rw [← htoFinset, List.toFinset_card_of_nodup (orderedSegHeads_nodup L)]

/-- Equivalence between `{u : Fin m // u ∈ L.segHeads}` and `Fin L.segHeads.card` induced by
`orderedSegHeads L`. -/
noncomputable def orderedHeadEquiv {m : ℕ} (L : LabeledTrunkData (Fin m)) :
    {u : Fin m // u ∈ L.segHeads} ≃ Fin L.segHeads.card where
  toFun u := ⟨(orderedSegHeads L).idxOf u.1, by
    rw [← orderedSegHeads_length L]
    exact List.idxOf_lt_length_iff.mpr ((mem_orderedSegHeads_iff L u.1).mpr u.2)⟩
  invFun i := ⟨(orderedSegHeads L)[i.1]'(by rw [orderedSegHeads_length]; exact i.2),
    (mem_orderedSegHeads_iff L _).mp (List.getElem_mem _)⟩
  left_inv u := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_orderedSegHeads_iff L u.1).mpr u.2))
  right_inv i := by
    apply Fin.ext
    exact (orderedSegHeads_nodup L).idxOf_getElem i.1 (by rw [orderedSegHeads_length]; exact i.2)

lemma orderedHeadEquiv_root {m : ℕ} (L : LabeledTrunkData (Fin m)) :
    orderedHeadEquiv L ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩ =
      ⟨0, Finset.card_pos.mpr ⟨L.trunkRoot, L.trunkRoot_mem_segHeads⟩⟩ := by
  apply Fin.ext
  change (orderedSegHeads L).idxOf L.trunkRoot = 0
  simp [orderedSegHeads]

/-- Deterministic-numbering version of `projectChar`: identical to `projectChar` except using
`orderedHeadEquiv` (`trunkRoot` at `0`, remaining segment heads in ascending `Fin` order). -/
noncomputable def projectCharModel (w W : ℕ) (addCost : Bool) (q : BKState w W)
    (B X' : Finset ℕ) (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card) : BKState w W :=
  if hne : X'.Nonempty then
    let L := stateTrunkData q hX'_sub hne hq
    let m' := L.segHeads.card
    have hX'_le : X'.card ≤ W + 1 := le_trans (Finset.card_le_card hX'_sub) hq.1
    have hB_ne : B.card ≠ 0 := Finset.card_ne_zero.mpr (hne.mono hX'_sub)
    have hq_node : ∀ i : Fin q.1.1,
        (∀ x ∈ q.2.alpha i, x.1 < B.card) ∧
        (q.2.seq i).1 ≠ [] ∧
        (∀ c ∈ (q.2.seq i).1, (q.2.alpha i).card + c ≤ w + 1) := by
      have hq2 := hq.2
      simp only [hB_ne, ↓reduceDIte] at hq2
      exact hq2.choose_spec.choose_spec.1
    let delta : Fin q.1.1 → ℕ := fun i =>
      if addCost then (decodeBnd B (q.2.alpha i) \ X').card else 0
    let cost : Fin q.1.1 → List ℕ := fun i => (q.2.seq i).1.map (· + delta i)
    have hcost_ne : ∀ u ∈ L.trunkNodes, cost u ≠ [] := fun i _ h =>
      (hq_node i).2.1 (List.map_eq_nil_iff.mp h)
    have hcost_bd : ∀ u ∈ L.trunkNodes, ∀ c ∈ cost u, (L.α u).card + c ≤ w + 1 := fun i _ c hc => by
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hbd := (hq_node i).2.2 c₀ hc₀
      have hcard_dec : (decodeBnd B (q.2.alpha i)).card = (q.2.alpha i).card :=
        card_decodeBnd (hq_node i).1
      have hsplit := Finset.card_inter_add_card_sdiff (decodeBnd B (q.2.alpha i)) X'
      change (decodeBnd B (q.2.alpha i) ∩ X').card + (c₀ + delta i) ≤ w + 1
      cases addCost <;> simp only [delta, Bool.false_eq_true, ↓reduceIte] <;> wr_omega
    have hm_le : m' ≤ bkMaxNodes W := by
      have h1 := L.segHeads_card_le
      have hLX : L.X = X' := rfl
      rw [hLX] at h1
      unfold bkMaxNodes
      have hsq : X'.card ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left hX'_le 2
      wr_omega
    let eO := orderedHeadEquiv L
    let par : Fin m' → Option (Fin m') := fun i => (L.headParent (eO.symm i)).map eO
    let alph : Fin m' → Finset (Fin (W + 1)) := fun i => encodeBnd L.X (L.α (eO.symm i).1)
    let sq : Fin m' → BKTypicalSeq w := fun i =>
      let h := eO.symm i
      let raw := (L.segPath h.1).flatMap cost
      have hne_raw : raw ≠ [] := by
        have hne_P := L.segPath_ne_nil h.2
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne_P
        simp only [raw, hx, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro hc0
        exact absurd hc0 (hcost_ne x (L.segPath_mem_spec h.2 (by rw [hx]; exact List.mem_cons_self)).1)
      have hbd_raw : ∀ c ∈ raw, c ≤ w + 1 := by
        intro c hc
        obtain ⟨u, huP, hcu⟩ := List.mem_flatMap.mp hc
        have huK := (L.segPath_mem_spec h.2 huP).1
        have := hcost_bd u huK c hcu
        wr_omega
      ⟨typicalSeq raw, typicalSeq_mem_allTypicalSeqs hne_raw hbd_raw⟩
    ⟨⟨m', Nat.lt_succ_of_le hm_le⟩, ⟨par, alph, sq⟩⟩
  else
    emptyBKState w W

/-- `projectCharModel` is trunk-isomorphic to `projectChar`. -/
theorem projectCharModel_iso (w W : ℕ) (addCost : Bool) (q : BKState w W)
    (B X' : Finset ℕ) (hX'_sub : X' ⊆ B) (hq : q.IsValid B.card) :
    BKCharIso (projectCharModel w W addCost q B X' hX'_sub hq)
      (projectChar w W addCost q B X' hX'_sub hq) := by
  by_cases hne : X'.Nonempty
  · simp only [projectCharModel, projectChar, hne, ↓reduceDIte]
    let L := stateTrunkData q hX'_sub hne hq
    let e : Fin L.segHeads.card ≃ Fin L.segHeads.card := (orderedHeadEquiv L).symm.trans L.headEquiv
    refine ⟨e, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · change (L.headParent (L.headEquiv.symm (L.headEquiv ((orderedHeadEquiv L).symm i)))).map L.headEquiv =
        ((L.headParent ((orderedHeadEquiv L).symm i)).map (orderedHeadEquiv L)).map (L.headEquiv ∘ (orderedHeadEquiv L).symm)
      rw [Equiv.symm_apply_apply, Option.map_map]
      congr 1; funext x; simp
    · change encodeBnd L.X (L.α (L.headEquiv.symm (L.headEquiv ((orderedHeadEquiv L).symm i))).1) =
        encodeBnd L.X (L.α ((orderedHeadEquiv L).symm i).1)
      rw [Equiv.symm_apply_apply]
    · change (L.compress _ _ _ _).2.seq (L.headEquiv ((orderedHeadEquiv L).symm i)) = _
      apply Subtype.ext
      simp only [LabeledTrunkData.compress, Equiv.symm_apply_apply]
      rfl
  · simp only [projectCharModel, projectChar, hne, ↓reduceDIte]
    exact bkCharIso_refl _

/-- Representation of a `Finset (BKState w W)` (state of `bkAutomatonDet w W`) by a pairwise
non-isomorphic list `qs : List (BKState w W)` up to `BKCharIso`. -/
def BKStateSetRep {w W : ℕ} (qs : List (BKState w W)) (S : Finset (BKState w W)) : Prop :=
  (∀ q ∈ qs, ∃ q' ∈ S, BKCharIso q q') ∧
  (∀ q' ∈ S, ∃ q ∈ qs, BKCharIso q q') ∧
  qs.Pairwise (fun a b => ¬ BKCharIso a b)

/-- At the boundaryless root (`X = ∅`), `BKStateSetRep` determines `(bkAutomatonDet w W).accept`
exactly via `∃ q ∈ qs, q.1.1 = 0`. -/
theorem bkStateSetRep_accept_iff {w W : ℕ} {qs : List (BKState w W)} {S : Finset (BKState w W)}
    (hrep : BKStateSetRep qs S) :
    (bkAutomatonDet w W).accept S ↔ ∃ q ∈ qs, q.1.1 = 0 := by
  change (∃ q' ∈ S, q' = emptyBKState w W) ↔ ∃ q ∈ qs, q.1.1 = 0
  constructor
  · rintro ⟨q', hq'S, rfl⟩
    obtain ⟨q, hq_qs, hiso⟩ := hrep.2.1 _ hq'S
    have h0 := (bkCharIso_empty_iff.mp hiso)
    exact ⟨q, hq_qs, by rw [h0]; rfl⟩
  · rintro ⟨q, hq_qs, h0⟩
    have hq_eq : q = emptyBKState w W := bkState_eq_empty_of_fst_zero h0
    obtain ⟨q', hq'S, hiso⟩ := hrep.1 q hq_qs
    have hq'_eq : q' = emptyBKState w W := bkCharIso_empty_iff.mp (bkCharIso_symm (hq_eq ▸ hiso))
    exact ⟨q', hq'S, hq'_eq⟩

end BKAlgorithmicMath

/-! ## Section 4: Verified Word-RAM Core Primitives for `BKState w W` -/

section WramBKCore

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-- Contiguous slice `[par] ++ alpha[0..W]` of node `i` inside `encodeBKState w W q`. -/
lemma encodeBKState_slice_parAlpha (w W : ℕ) (q : BKState w W) {i : ℕ} (hi : i < q.1.1) :
    ((encodeBKState w W q).drop (1 + i * bkNodeWords w W)).take (W + 2) =
      [match q.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1] ++
      (List.finRange (W + 1)).map (fun k => if k ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0) := by
  have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
  have hlen_l : (((encodeBKState w W q).drop (1 + i * bkNodeWords w W)).take (W + 2)).length = W + 2 := by
    rw [List.length_take, List.length_drop, encodeBKState_length]
    unfold bkStateWords bkNodeWords
    have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  have hlen_r : ([match q.2.parent ⟨i, hi⟩ with | none => 0 | some p => p.1 + 1] ++
      (List.finRange (W + 1)).map (fun k => if k ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0)).length = W + 2 := by
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]; wr_omega
  apply List.ext_getElem (hlen_l.trans hlen_r.symm)
  intro j hj1 hj2
  rw [List.getElem_take, List.getElem_drop]
  cases j with
  | zero =>
    simpa [Nat.add_zero] using encodeBKState_getElem_par w W q hi
  | succ k =>
    have hk : k < W + 1 := by wr_omega
    have hidx : 1 + i * bkNodeWords w W + (k + 1) = 1 + i * bkNodeWords w W + 1 + k := by wr_omega
    simp only [hidx]
    rw [encodeBKState_getElem_alpha w W q hi hk]
    rw [List.getElem_append_right (by simp)]
    simp

/-- Contiguous slice `alpha[0..W]` of node `i` inside `encodeBKState w W q`. -/
lemma encodeBKState_slice_alpha (w W : ℕ) (q : BKState w W) {i : ℕ} (hi : i < q.1.1) :
    ((encodeBKState w W q).drop (1 + i * bkNodeWords w W + 1)).take (W + 1) =
      (List.finRange (W + 1)).map (fun k => if k ∈ q.2.alpha ⟨i, hi⟩ then 1 else 0) := by
  have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
  have hlen_l : (((encodeBKState w W q).drop (1 + i * bkNodeWords w W + 1)).take (W + 1)).length = W + 1 := by
    rw [List.length_take, List.length_drop, encodeBKState_length]
    unfold bkStateWords bkNodeWords
    have : (i + 1) * (W + 2 * w + 6) ≤ bkMaxNodes W * (W + 2 * w + 6) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  apply List.ext_getElem (by rw [hlen_l]; simp)
  intro k hk1 hk2
  rw [List.getElem_take, List.getElem_drop]
  have hk : k < W + 1 := by wr_omega
  rw [encodeBKState_getElem_alpha w W q hi hk]
  simp

/-! ### 4.0: In-place slice equality (`sliceEqual`) -/

/-- Compare slices `xs[offA .. offA + len)` and `ys[offB .. offB + len)` without splitting `Assn.list`. -/
wram_def sliceEqual (pa, offA, pb, offB, len) {
  for k in 0 .. len {
    if mem[pa + offA + k] == mem[pb + offB + k] {
      skip
    } else {
      return 0
    }
  }
  return 1
}

def sliceEqualSpec (ws : ℕ) : Spec (List ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (xs, offA, ys, offB, len) args =>
    ⨆ (pa : ℕ) (pb : ℕ),
      ⌜args = [pa, offA, pb, offB, len] ∧
        offA + len ≤ xs.length ∧ offB + len ≤ ys.length ∧ 1 < 2 ^ ws⌝ *
        Assn.list pa xs * Assn.list pb ys
  post := fun (xs, offA, ys, offB, len) args r =>
    ⨆ (pa : ℕ) (pb : ℕ),
      ⌜args = [pa, offA, pb, offB, len] ∧
        r = if (xs.drop offA).take len = (ys.drop offB).take len then 1 else 0⌝ *
        Assn.list pa xs * Assn.list pb ys

theorem sliceEqual_meets {ws : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some sliceEqual) :
    Meets ws p f ((sliceEqualSpec ws).withCost fun x _ => 30 * x.2.2.2.2 + 20) := by
  sep_enter ⟨xs, offA, ys, offB, len⟩
  sep_words
  sep_for fun k =>
    ⟨[pa, offA, pb, offB, len, k],
     k ≤ len ∧ (xs.drop offA).take k = (ys.drop offB).take k,
     18 * (len - k) + 4,
     [Assn.list pa xs, Assn.list pb ys]⟩
  · sep_run
    · rw [List.take_add_one, List.take_add_one, hinv_1,
        List.getElem?_eq_getElem (by rw [List.length_drop]; wr_omega),
        List.getElem?_eq_getElem (by rw [List.length_drop]; wr_omega),
        List.getElem_drop, List.getElem_drop, hcond]
    · split
      · rename_i heq
        have hget := congrArg (fun l => l.getD k 0) heq
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getD_eq_getElem _ _ (by rw [List.length_take, List.length_drop]; wr_omega),
            List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop] at hget
        exact absurd hget hcond
      · rfl
  · sep_run

/-! ### 4.1: Edge coverage (`bkCoversEdge`, `bkEdgesCovRow`, `bkEdgesCov`) -/

/-- Boolean adjacency matrix encoding of edge set `J` on boundary `B` (in sorted order of `B`):
entry `u * B.card + v` is `1` iff `u ≠ v` and `s((B.sort)[u], (B.sort)[v]) ∈ J`. -/
noncomputable def encodeBndAdj (B : Finset ℕ) (J : Finset (Sym2 ℕ)) : List ℕ :=
  (List.range (B.card * B.card)).map fun idx =>
    let u := idx / B.card
    let v := idx % B.card
    if hu : u < B.card then
      if hv : v < B.card then
        if u ≠ v ∧ s((B.sort (· ≤ ·))[u]'(by rw [Finset.length_sort]; exact hu),
                     (B.sort (· ≤ ·))[v]'(by rw [Finset.length_sort]; exact hv)) ∈ J then 1 else 0
      else 0
    else 0

lemma encodeBndAdj_length (B : Finset ℕ) (J : Finset (Sym2 ℕ)) :
    (encodeBndAdj B J).length = B.card * B.card := by
  simp [encodeBndAdj]

lemma encodeBndAdj_getElem (B : Finset ℕ) (J : Finset (Sym2 ℕ)) {u v : ℕ}
    (hu : u < B.card) (hv : v < B.card) :
    (encodeBndAdj B J)[u * B.card + v]'(by
      rw [encodeBndAdj_length]
      have : (u + 1) * B.card ≤ B.card * B.card := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega) =
    if u ≠ v ∧ s((B.sort (· ≤ ·))[u]'(by rw [Finset.length_sort]; exact hu),
                 (B.sort (· ≤ ·))[v]'(by rw [Finset.length_sort]; exact hv)) ∈ J then 1 else 0 := by
  have hdiv : (u * B.card + v) / B.card = u := by
    rw [Nat.mul_comm, Nat.mul_add_div (by wr_omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (u * B.card + v) % B.card = v := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [encodeBndAdj, List.getElem_map, List.getElem_range, hdiv, hmod, hu, hv, ↓reduceDIte]

/-- Buffer-level single-pair coverage predicate (independent of `BKState` types). -/
def BufPairCov (buf : List ℕ) (tw W u v : ℕ) : Prop :=
  ∃ i < buf.getD 0 0,
    buf.getD (1 + i * bkNodeWords tw W + 1 + u) 0 ≠ 0 ∧
    buf.getD (1 + i * bkNodeWords tw W + 1 + v) 0 ≠ 0

/-- Buffer-level row edge coverage predicate. -/
def BufEdgesCovRow (buf : List ℕ) (tw W b : ℕ) (adj : List ℕ) (u : ℕ) : Prop :=
  ∀ v < b, adj.getD (u * b + v) 0 ≠ 0 → BufPairCov buf tw W u v

/-- Buffer-level full edge coverage predicate. -/
def BufEdgesCov (buf : List ℕ) (tw W b : ℕ) (adj : List ℕ) : Prop :=
  ∀ u < b, BufEdgesCovRow buf tw W b adj u

theorem bufPairCov_encodeBKState_iff {tw W : ℕ} (q : BKState tw W) {u v : ℕ}
    (hu : u < W + 1) (hv : v < W + 1) :
    BufPairCov (encodeBKState tw W q) tw W u v ↔
      ∃ i : Fin q.1.1, ⟨u, hu⟩ ∈ q.2.alpha i ∧ ⟨v, hv⟩ ∈ q.2.alpha i := by
  have hlen : (encodeBKState tw W q).length = bkStateWords tw W := encodeBKState_length tw W q
  have h0 : (encodeBKState tw W q).getD 0 0 = q.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q
  have hnode_lt : ∀ i < q.1.1, ∀ k < W + 1,
      1 + i * bkNodeWords tw W + 1 + k < (encodeBKState tw W q).length := by
    intro i hi k hk
    rw [hlen]; unfold bkStateWords bkNodeWords
    have hiM : i < bkMaxNodes W := by have := q.1.2; wr_omega
    have : (i + 1) * (W + 2 * tw + 6) ≤ bkMaxNodes W * (W + 2 * tw + 6) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  unfold BufPairCov
  rw [h0]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.getD_eq_getElem _ _ (hnode_lt i hi u hu), encodeBKState_getElem_alpha tw W q hi hu] at h1
    rw [List.getD_eq_getElem _ _ (hnode_lt i hi v hv), encodeBKState_getElem_alpha tw W q hi hv] at h2
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · by_contra hc; simp [hc] at h1
    · by_contra hc; simp [hc] at h2
  · rintro ⟨⟨i, hi⟩, h1, h2⟩
    refine ⟨i, hi, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (hnode_lt i hi u hu), encodeBKState_getElem_alpha tw W q hi hu]; simp [h1]
    · rw [List.getD_eq_getElem _ _ (hnode_lt i hi v hv), encodeBKState_getElem_alpha tw W q hi hv]; simp [h2]

theorem bufEdgesCov_encodeBKState_iff {tw W : ℕ} (q : BKState tw W) {B : Finset ℕ}
    {J : Finset (Sym2 ℕ)} (hb : B.card ≤ W + 1) :
    BufEdgesCov (encodeBKState tw W q) tw W B.card (encodeBndAdj B J) ↔ BKEdgesCovered B J q := by
  unfold BufEdgesCov BufEdgesCovRow
  constructor
  · intro hadj u v huv hne huB hvB
    have hu_sort : u ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr huB
    have hv_sort : v ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hvB
    obtain ⟨iu, hiu_len, hiu_get⟩ := List.getElem_of_mem hu_sort
    obtain ⟨iv, hiv_len, hiv_get⟩ := List.getElem_of_mem hv_sort
    have hiu : iu < B.card := by rwa [Finset.length_sort] at hiu_len
    have hiv : iv < B.card := by rwa [Finset.length_sort] at hiv_len
    have hne_i : iu ≠ iv := fun h => hne (by subst h; rw [← hiu_get, ← hiv_get])
    have hidx : iu * B.card + iv < (encodeBndAdj B J).length := by
      rw [encodeBndAdj_length]
      have : (iu + 1) * B.card ≤ B.card * B.card := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hnz : (encodeBndAdj B J).getD (iu * B.card + iv) 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ hidx, encodeBndAdj_getElem B J hiu hiv]
      have : s((B.sort (· ≤ ·))[iu]'hiu_len, (B.sort (· ≤ ·))[iv]'hiv_len) ∈ J := by
        rw [hiu_get, hiv_get]; exact huv
      simp [hne_i, this]
    obtain ⟨i, h1, h2⟩ := (bufPairCov_encodeBKState_iff q (by wr_omega) (by wr_omega)).mp (hadj iu hiu iv hiv hnz)
    exact ⟨i, mem_decodeBnd_iff.mpr ⟨⟨iu, by wr_omega⟩, h1, hiu_len, hiu_get⟩,
      mem_decodeBnd_iff.mpr ⟨⟨iv, by wr_omega⟩, h2, hiv_len, hiv_get⟩⟩
  · intro hcov iu hiu iv hiv hnz
    have hidx : iu * B.card + iv < (encodeBndAdj B J).length := by
      rw [encodeBndAdj_length]
      have : (iu + 1) * B.card ≤ B.card * B.card := Nat.mul_le_mul_right _ (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    rw [List.getD_eq_getElem _ _ hidx, encodeBndAdj_getElem B J hiu hiv] at hnz
    have hiu_len : iu < (B.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hiu
    have hiv_len : iv < (B.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hiv
    have hcond : iu ≠ iv ∧ s((B.sort (· ≤ ·))[iu]'hiu_len, (B.sort (· ≤ ·))[iv]'hiv_len) ∈ J := by
      by_contra h; simp [h] at hnz
    let u := (B.sort (· ≤ ·))[iu]'hiu_len
    let v := (B.sort (· ≤ ·))[iv]'hiv_len
    have huB : u ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiu_len)
    have hvB : v ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiv_len)
    have hne : u ≠ v := fun h => hcond.1 ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp h)
    obtain ⟨i, hu_dec, hv_dec⟩ := hcov u v hcond.2 hne huB hvB
    obtain ⟨ju, hju_mem, hju_len, hju_get⟩ := mem_decodeBnd_iff.mp hu_dec
    obtain ⟨jv, hjv_mem, hjv_len, hjv_get⟩ := mem_decodeBnd_iff.mp hv_dec
    have hju_eq : ju = ⟨iu, by wr_omega⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp hju_get)
    have hjv_eq : jv = ⟨iv, by wr_omega⟩ :=
      Fin.ext ((List.Nodup.getElem_inj_iff (B.sort_nodup (· ≤ ·))).mp hjv_get)
    exact (bufPairCov_encodeBKState_iff q (by wr_omega) (by wr_omega)).mpr
      ⟨i, hju_eq ▸ hju_mem, hjv_eq ▸ hjv_mem⟩

/-- Single-edge coverage scan: checks `BufPairCov buf tw W u v`. -/
wram_def bkCoversEdge (pq, tw, W, u, v) {
  m := mem[pq]
  stride := W + 2 * tw + 6
  base := 0
  au := 0
  av := 0
  for i in 0 .. m {
    base := pq + 1 + i * stride + 1
    au := mem[base + u]
    if au {
      av := mem[base + v]
      if av {
        return 1
      }
    }
  }
  return 0
}

noncomputable def bkCoversEdgeSpec (ws : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W, u, v) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, u, v] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ u < W + 1 ∧ v < W + 1 ∧
        bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf
  post := fun (buf, tw, W, u, v) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, tw, W, u, v] ∧ r = if BufPairCov buf tw W u v then 1 else 0⌝ *
        Assn.list pq buf

theorem bkCoversEdge_meets {ws : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bkCoversEdge) :
    Meets ws p f ((bkCoversEdgeSpec ws).withCost fun (buf, _, _, _, _) _ =>
      48 * buf.getD 0 0 + 44) := by
  sep_enter ⟨buf, tw, W, u, v⟩
  sep_words
  have hlen_pos : 0 < buf.length := by rw [h]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hbase_le : ∀ i < buf.getD 0 0, 1 + i * bkNodeWords tw W + 1 + (W + 1) ≤ buf.length := by
    intro i hi
    rw [h]; unfold bkStateWords bkNodeWords
    have : (i + 1) * (W + 2 * tw + 6) ≤ bkMaxNodes W * (W + 2 * tw + 6) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := by
    have hM1 : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
    have hmul : bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
      Nat.le_mul_of_pos_left _ hM1
    unfold bkStateWords at h_4
    unfold bkNodeWords at h_4 hmul
    wr_omega
  sep_run
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[pq, tw, W, u, v, buf[0]'hlen_pos, W + 2 * tw + 6, t.1, t.2.1, t.2.2, i],
     i ≤ buf.getD 0 0 ∧ ∀ j < i, ¬ (buf.getD (1 + j * bkNodeWords tw W + 1 + u) 0 ≠ 0 ∧
       buf.getD (1 + j * bkNodeWords tw W + 1 + v) 0 ≠ 0),
     30 * (buf.getD 0 0 - i) + 4,
     [Assn.list pq buf]⟩) with ⟨b0, au0, av0⟩
  · have hhi' : i < buf.getD 0 0 := hget0 ▸ hhi
    have hbu : 1 + i * (W + 2 * tw + 6) + 1 + u < buf.length := by
      have := hbase_le i hhi'; unfold bkNodeWords at this; wr_omega
    have hbv : 1 + i * (W + 2 * tw + 6) + 1 + v < buf.length := by
      have := hbase_le i hhi'; unfold bkNodeWords at this; wr_omega
    have hbuf_end : pq + buf.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos hlen_pos)
    have hbase_w : pq + 1 + i * (W + 2 * tw + 6) + 1 < 2 ^ ws := by wr_omega
    sep_step
    subst hbase
    sep_step
    subst hau
    sep_step
    · sep_step
      subst hav
      sep_step
      · have hex : BufPairCov buf tw W u v := by
          refine ⟨i, hhi', ?_, ?_⟩
          · unfold bkNodeWords
            rw [show 1 + i * (W + 2 * tw + 6) + 1 + u = i * (W + 2 * tw + 6) + u + 2 by wr_omega,
                List.getD_eq_getElem _ _ (by wr_omega)]
            exact hcond
          · unfold bkNodeWords
            rw [show 1 + i * (W + 2 * tw + 6) + 1 + v = i * (W + 2 * tw + 6) + v + 2 by wr_omega,
                List.getD_eq_getElem _ _ (by wr_omega)]
            exact hcond_1
        sep_run
      · sep_run
        intro j hj hboth
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hji | rfl
        · exact hinv_1 j hji hboth
        · have h2 := hboth.2
          unfold bkNodeWords at h2
          rw [show 1 + j * (W + 2 * tw + 6) + 1 + v = j * (W + 2 * tw + 6) + v + 2 by wr_omega,
              List.getD_eq_getElem _ _ (by wr_omega)] at h2
          exact h2 hcond_1
    · sep_run
      intro j hj hboth
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hji | rfl
      · exact hinv_1 j hji hboth
      · have h1 := hboth.1
        unfold bkNodeWords at h1
        rw [show 1 + j * (W + 2 * tw + 6) + 1 + u = j * (W + 2 * tw + 6) + u + 2 by wr_omega,
            List.getD_eq_getElem _ _ (by wr_omega)] at h1
        exact h1 hcond
  · have hno : ¬ BufPairCov buf tw W u v := by
      rintro ⟨j, hj, h1, h2⟩; exact hinv_1 j (hget0 ▸ hj) ⟨h1, h2⟩
    sep_run

/-- Row check for `bkEdgesCov`: checks `BufEdgesCovRow buf tw W b adj u`. -/
wram_def bkEdgesCovRow (covP : ℕ) (pq, tw, W, b, padj, u) {
  rowOff := u * b
  ok := 0
  for v in 0 .. b {
    if mem[padj + rowOff + v] {
      ok := covP(pq, tw, W, u, v)
      if ok == 0 {
        return 0
      }
    }
  }
  return 1
}

noncomputable def bkEdgesCovRowSpec (ws : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (buf, tw, W, b, adj, u) args =>
    ⨆ (pq : ℕ) (padj : ℕ),
      ⌜args = [pq, tw, W, b, padj, u] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ b ≤ W + 1 ∧ u < b ∧ adj.length = b * b ∧
        bkStateWords tw W + b * b + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list padj adj
  post := fun (buf, tw, W, b, adj, u) args r =>
    ⨆ (pq : ℕ) (padj : ℕ),
      ⌜args = [pq, tw, W, b, padj, u] ∧
        r = if BufEdgesCovRow buf tw W b adj u then 1 else 0⌝ *
        Assn.list pq buf * Assn.list padj adj

theorem bkEdgesCovRow_meets {ws : ℕ} {p : Program} {f covP : ℕ} {Tcov : ℕ → ℕ}
    (hp : p.procs[f]? = some (bkEdgesCovRow covP))
    (hcov : Meets ws p covP ((bkCoversEdgeSpec ws).withCost fun x _ => Tcov (x.1.getD 0 0))) :
    Meets ws p f ((bkEdgesCovRowSpec ws).withCost fun (buf, _, _, b, _, _) _ =>
      b * (Tcov (buf.getD 0 0) + 40) + 32) := by
  sep_enter ⟨buf, tw, W, b, adj, u⟩
  sep_words
  have hmul : (u + 1) * b ≤ b * b := Nat.mul_le_mul_right _ h_3
  have hrow_lt : u * b < b * b := by rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
  sep_run
  sep_for (fun v (ok0 : ℕ) =>
    ⟨[pq, tw, W, b, padj, u, u * b, ok0, v],
     v ≤ b ∧ ∀ v' < v, adj.getD (u * b + v') 0 ≠ 0 → BufPairCov buf tw W u v',
     (b - v) * (Tcov (buf.getD 0 0) + 24) + 4,
     [Assn.list pq buf, Assn.list padj adj]⟩) with ok0
  · have hv_pos : u * b + v < adj.length := by rw [h_4]; rw [Nat.add_mul, Nat.one_mul] at hmul; wr_omega
    have hmul_c : (b - v) * (Tcov (buf.getD 0 0) + 24) =
        (Tcov (buf.getD 0 0) + 24) + (b - (v + 1)) * (Tcov (buf.getD 0 0) + 24) := by
      conv_lhs => rw [show b - v = 1 + (b - (v + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    sep_run
    · have h1 : (1 : ℤ) ≤ (b : ℤ) - (v : ℤ) := by wr_omega
      have h2 : (0 : ℤ) ≤ (Tcov (buf[0]?.getD 0) : ℤ) + 24 := by positivity
      wr_nlinarith
    · rw [hok] at hcond_1
      have hnot_pc : ¬ BufPairCov buf tw W u v := by intro hpc; simp [hpc] at hcond_1
      have hnot : ¬ BufEdgesCovRow buf tw W b adj u := fun hrow =>
        hnot_pc (hrow v hhi (by rwa [List.getD_eq_getElem _ _ hv_pos]))
      simp [hnot]
    · rw [hok] at hcond_1
      have hpc : BufPairCov buf tw W u v := by
        by_contra hno; rw [ite_eq_right hno] at hcond_1; exact hcond_1 rfl
      intro v' hv' hnz
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv') with hvv | rfl
      · exact hinv_1 v' hvv hnz
      · exact hpc
    · intro v' hv' hnz
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv') with hvv | rfl
      · exact hinv_1 v' hvv hnz
      · rw [List.getD_eq_getElem _ _ hv_pos] at hnz; exact (hnz hcond).elim
  · have hrow : BufEdgesCovRow buf tw W b adj u := fun v hv hnz => hinv_1 v hv hnz
    sep_run

/-- Full edge coverage check: decides `BufEdgesCov buf tw W b adj` (`↔ BKEdgesCovered B J q`). -/
wram_def bkEdgesCov (rowP : ℕ) (pq, tw, W, b, padj) {
  ok := 0
  for u in 0 .. b {
    ok := rowP(pq, tw, W, b, padj, u)
    if ok == 0 {
      return 0
    }
  }
  return 1
}

noncomputable def bkEdgesCovSpec (ws : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (buf, tw, W, b, adj) args =>
    ⨆ (pq : ℕ) (padj : ℕ),
      ⌜args = [pq, tw, W, b, padj] ∧ buf.length = bkStateWords tw W ∧
        buf.getD 0 0 ≤ bkMaxNodes W ∧ b ≤ W + 1 ∧ adj.length = b * b ∧
        bkStateWords tw W + b * b + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list padj adj
  post := fun (buf, tw, W, b, adj) args r =>
    ⨆ (pq : ℕ) (padj : ℕ),
      ⌜args = [pq, tw, W, b, padj] ∧
        r = if BufEdgesCov buf tw W b adj then 1 else 0⌝ *
        Assn.list pq buf * Assn.list padj adj

theorem bkEdgesCov_meets {ws : ℕ} {p : Program} {f rowP : ℕ} {Trow : ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (bkEdgesCov rowP))
    (hrow : Meets ws p rowP ((bkEdgesCovRowSpec ws).withCost fun x _ =>
      Trow x.2.2.2.1 (x.1.getD 0 0))) :
    Meets ws p f ((bkEdgesCovSpec ws).withCost fun (buf, _, _, b, _) _ =>
      b * (Trow b (buf.getD 0 0) + 32) + 30) := by
  sep_enter ⟨buf, tw, W, b, adj⟩
  sep_words
  sep_run
  sep_for (fun u (ok0 : ℕ) =>
    ⟨[pq, tw, W, b, padj, ok0, u],
     u ≤ b ∧ ∀ u' < u, BufEdgesCovRow buf tw W b adj u',
     (b - u) * (Trow b (buf.getD 0 0) + 18) + 4,
     [Assn.list pq buf, Assn.list padj adj]⟩) with ok0
  · have hmul_c : (b - u) * (Trow b (buf.getD 0 0) + 18) =
        (Trow b (buf.getD 0 0) + 18) + (b - (u + 1)) * (Trow b (buf.getD 0 0) + 18) := by
      conv_lhs => rw [show b - u = 1 + (b - (u + 1)) by wr_omega]
      rw [Nat.add_mul, Nat.one_mul]
    sep_run
    · have h1 : (1 : ℤ) ≤ (b : ℤ) - (u : ℤ) := by wr_omega
      have h2 : (0 : ℤ) ≤ (Trow b (buf[0]?.getD 0) : ℤ) + 18 := by positivity
      wr_nlinarith
    · rw [hok] at hcond
      have hnot_r : ¬ BufEdgesCovRow buf tw W b adj u := by intro hr; simp [hr] at hcond
      have hnot : ¬ BufEdgesCov buf tw W b adj := fun hcov => hnot_r (hcov u hhi)
      simp [hnot]
    · rw [hok] at hcond
      have hr : BufEdgesCovRow buf tw W b adj u := by
        by_contra hno; rw [ite_eq_right hno] at hcond; exact hcond rfl
      intro u' hu'
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu') with huu | rfl
      · exact hinv_1 u' huu
      · exact hr
  · have hcov : BufEdgesCov buf tw W b adj := fun u hu => hinv_1 u hu
    sep_run

/-! ### 4.2: Same-trunk check (`bkSameTrunk`, reusing `sliceEqual`) -/

/-- Exact same-trunk predicate on `q₁, q₂ : BKState w W`: equal node count, parent, and alpha. -/
def SameTrunk {w W : ℕ} (q₁ q₂ : BKState w W) : Prop :=
  ∃ h : q₁.1 = q₂.1,
    (∀ i : Fin q₁.1.1,
      (q₁.2.parent i).map (Fin.cast (congrArg Fin.val h)) =
        q₂.2.parent (i.cast (congrArg Fin.val h))) ∧
    (∀ i : Fin q₁.1.1, q₁.2.alpha i = q₂.2.alpha (i.cast (congrArg Fin.val h)))

/-- Buffer-level same-trunk predicate. -/
def BufSameTrunk (buf1 buf2 : List ℕ) (tw W : ℕ) : Prop :=
  buf1.getD 0 0 = buf2.getD 0 0 ∧
  ∀ i < buf1.getD 0 0,
    (buf1.drop (1 + i * bkNodeWords tw W)).take (W + 2) =
      (buf2.drop (1 + i * bkNodeWords tw W)).take (W + 2)

theorem bufSameTrunk_encodeBKState_iff {tw W : ℕ} (q1 q2 : BKState tw W) :
    BufSameTrunk (encodeBKState tw W q1) (encodeBKState tw W q2) tw W ↔ SameTrunk q1 q2 := by
  have hlen1 : (encodeBKState tw W q1).length = bkStateWords tw W := encodeBKState_length tw W q1
  have hlen2 : (encodeBKState tw W q2).length = bkStateWords tw W := encodeBKState_length tw W q2
  have h01 : (encodeBKState tw W q1).getD 0 0 = q1.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen1]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q1
  have h02 : (encodeBKState tw W q2).getD 0 0 = q2.1.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen2]; unfold bkStateWords; wr_omega)]
    exact encodeBKState_getElem_zero tw W q2
  unfold BufSameTrunk
  rw [h01, h02]
  constructor
  · rintro ⟨hm, hslice⟩
    refine ⟨Fin.ext hm, fun ⟨i, hi1⟩ => ?_, fun ⟨i, hi1⟩ => ?_⟩
    · have hs := hslice i hi1
      rw [encodeBKState_slice_parAlpha tw W q1 hi1, encodeBKState_slice_parAlpha tw W q2 (hm ▸ hi1)] at hs
      simp only [List.singleton_append, List.cons.injEq] at hs
      simp only [Fin.cast_mk]
      cases hp1 : q1.2.parent ⟨i, hi1⟩ with
      | none =>
        cases hp2 : q2.2.parent ⟨i, hm ▸ hi1⟩ with
        | none => rfl
        | some p => simp [hp1, hp2] at hs
      | some x =>
        cases hp2 : q2.2.parent ⟨i, hm ▸ hi1⟩ with
        | none => simp [hp1, hp2] at hs
        | some y =>
          simp only [hp1, hp2, Nat.add_right_cancel_iff] at hs
          exact congrArg some (Fin.ext hs.1)
    · have hs := hslice i hi1
      rw [encodeBKState_slice_parAlpha tw W q1 hi1, encodeBKState_slice_parAlpha tw W q2 (hm ▸ hi1)] at hs
      simp only [List.singleton_append, List.cons.injEq] at hs
      simp only [Fin.cast_mk]
      ext ⟨k, hk⟩
      have hget := congrArg (fun l => l.getD k 0) hs.2
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega),
          List.getD_eq_getElem _ _ (by simp; wr_omega),
          List.getElem_map, List.getElem_map, List.getElem_finRange] at hget
      by_cases h1 : (⟨k, hk⟩ : Fin (W + 1)) ∈ q1.2.alpha ⟨i, hi1⟩ <;>
        by_cases h2 : (⟨k, hk⟩ : Fin (W + 1)) ∈ q2.2.alpha ⟨i, hm ▸ hi1⟩ <;> simp [h1, h2] at hget ⊢
  · rintro ⟨h, hp, ha⟩
    have hm : q1.1.1 = q2.1.1 := congrArg Fin.val h
    refine ⟨hm, fun i hi1 => ?_⟩
    rw [encodeBKState_slice_parAlpha tw W q1 hi1, encodeBKState_slice_parAlpha tw W q2 (hm ▸ hi1)]
    have hpi := hp ⟨i, hi1⟩
    have hai := ha ⟨i, hi1⟩
    simp only [Fin.cast_mk] at hpi hai
    have hpar_eq : (match q1.2.parent ⟨i, hi1⟩ with | none => 0 | some p => p.1 + 1) =
        (match q2.2.parent ⟨i, hm ▸ hi1⟩ with | none => 0 | some p => p.1 + 1) := by
      cases hp1 : q1.2.parent ⟨i, hi1⟩ with
      | none =>
        rw [hp1, Option.map_none] at hpi; rw [← hpi]
      | some x =>
        rw [hp1, Option.map_some] at hpi; rw [← hpi]; rfl
    rw [hpar_eq, hai]

/-- Word-RAM procedure deciding `BufSameTrunk buf1 buf2 tw W` in a single loop calling `sliceEqual`. -/
wram_def bkSameTrunk (seqP : ℕ) (pq1, pq2, tw, W) {
  m1 := mem[pq1]
  m2 := mem[pq2]
  if m1 == m2 {
    stride := W + 2 * tw + 6
    off := 0
    ok := 0
    for i in 0 .. m1 {
      off := 1 + i * stride
      ok := seqP(pq1, off, pq2, off, W + 2)
      if ok == 0 {
        return 0
      }
    }
    return 1
  } else {
    return 0
  }
}

noncomputable def bkSameTrunkSpec (ws : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (buf1, buf2, tw, W) args =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ),
      ⌜args = [pq1, pq2, tw, W] ∧ buf1.length = bkStateWords tw W ∧
        buf2.length = bkStateWords tw W ∧ buf1.getD 0 0 ≤ bkMaxNodes W ∧
        buf2.getD 0 0 ≤ bkMaxNodes W ∧ bkStateWords tw W + 16 < 2 ^ ws⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2
  post := fun (buf1, buf2, tw, W) args r =>
    ⨆ (pq1 : ℕ) (pq2 : ℕ),
      ⌜args = [pq1, pq2, tw, W] ∧ r = if BufSameTrunk buf1 buf2 tw W then 1 else 0⌝ *
        Assn.list pq1 buf1 * Assn.list pq2 buf2

theorem bkSameTrunk_meets {ws : ℕ} {p : Program} {f seqP : ℕ} {Tseq : ℕ → ℕ}
    (hp : p.procs[f]? = some (bkSameTrunk seqP))
    (hseq : Meets ws p seqP ((sliceEqualSpec ws).withCost fun x _ => Tseq x.2.2.2.2)) :
    Meets ws p f ((bkSameTrunkSpec ws).withCost fun (buf1, _, _, W) _ =>
      buf1.getD 0 0 * (Tseq (W + 2) + 40) + 40) := by
  sep_enter ⟨buf1, buf2, tw, W⟩
  sep_words
  have hlen1_pos : 0 < buf1.length := by rw [h]; unfold bkStateWords; wr_omega
  have hlen2_pos : 0 < buf2.length := by rw [h_1]; unfold bkStateWords; wr_omega
  have hget1 : buf1[0]'hlen1_pos = buf1.getD 0 0 := (List.getD_eq_getElem _ _ hlen1_pos).symm
  have hget2 : buf2[0]'hlen2_pos = buf2.getD 0 0 := (List.getD_eq_getElem _ _ hlen2_pos).symm
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := by
    have hM1 : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
    have hmul : bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
      Nat.le_mul_of_pos_left _ hM1
    unfold bkStateWords at h_4
    unfold bkNodeWords at h_4 hmul
    wr_omega
  sep_step; sep_step
  sep_step
  · have hcond' : buf1.getD 0 0 = buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    sep_run
    sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[pq1, pq2, tw, W, buf1[0]'hlen1_pos, buf2[0]'hlen2_pos, W + 2 * tw + 6, t.1, t.2, i],
       i ≤ buf1.getD 0 0 ∧ ∀ j < i,
         (buf1.drop (1 + j * bkNodeWords tw W)).take (W + 2) =
           (buf2.drop (1 + j * bkNodeWords tw W)).take (W + 2),
       (buf1.getD 0 0 - i) * (Tseq (W + 2) + 24) + 4,
       [Assn.list pq1 buf1, Assn.list pq2 buf2]⟩) with ⟨off0, ok0⟩
    · have hhi' : i < buf1.getD 0 0 := hget1 ▸ hhi
      have hoff_le : 1 + i * (W + 2 * tw + 6) + (W + 2) ≤ bkStateWords tw W := by
        unfold bkStateWords bkNodeWords
        have : (i + 1) * (W + 2 * tw + 6) ≤ bkMaxNodes W * (W + 2 * tw + 6) :=
          Nat.mul_le_mul_right _ (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
      have hmul_c : (buf1.getD 0 0 - i) * (Tseq (W + 2) + 24) =
          (Tseq (W + 2) + 24) + (buf1.getD 0 0 - (i + 1)) * (Tseq (W + 2) + 24) := by
        conv_lhs => rw [show buf1.getD 0 0 - i = 1 + (buf1.getD 0 0 - (i + 1)) by wr_omega]
        rw [Nat.add_mul, Nat.one_mul]
      sep_step
      subst hoff
      sep_run
      · have h1 : (1 : ℤ) ≤ ((buf1[0]?.getD 0 : ℕ) : ℤ) - (i : ℤ) := by
          change (1 : ℤ) ≤ (buf1.getD 0 0 : ℤ) - (i : ℤ); wr_omega
        have h2 : (0 : ℤ) ≤ (Tseq (W + 2) : ℤ) + 24 := by positivity
        wr_nlinarith
      · rw [hok] at hcond_1
        have hne : (buf1.drop (1 + i * bkNodeWords tw W)).take (W + 2) ≠
            (buf2.drop (1 + i * bkNodeWords tw W)).take (W + 2) := by
          intro heq; unfold bkNodeWords at heq; simp [heq] at hcond_1
        have hnot : ¬ BufSameTrunk buf1 buf2 tw W := fun ⟨_, hs⟩ => hne (hs i hhi')
        simp [hnot]
      · rw [hok] at hcond_1
        have heq_s : (buf1.drop (1 + i * bkNodeWords tw W)).take (W + 2) =
            (buf2.drop (1 + i * bkNodeWords tw W)).take (W + 2) := by
          by_contra hne; unfold bkNodeWords at hne; rw [ite_eq_right hne] at hcond_1; exact hcond_1 rfl
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hji | rfl
        · exact hinv_1 j hji
        · exact heq_s
    · have hst : BufSameTrunk buf1 buf2 tw W :=
        ⟨hcond', fun j hj => hinv_1 j (hget1 ▸ hj)⟩
      sep_run
  · have hcond' : buf1.getD 0 0 ≠ buf2.getD 0 0 := by rw [← hget1, ← hget2]; exact hcond
    have hnot : ¬ BufSameTrunk buf1 buf2 tw W := fun ⟨hm, _⟩ => hcond' hm
    sep_run

/-! ### 4.3: Ancestor matrix and rooted-parent check (`bkCheckParBounds`, `bkAncWalk`, `bkAncMat`) -/

/-- Check that `buf` has valid parent indices for `m > 0`: `par[0] = 0`, and `1 ≤ par[i] ≤ m`
for all `1 ≤ i < m`. -/
def BufParBounds (buf : List ℕ) (stride m : ℕ) : Prop :=
  0 < m ∧ buf.getD 1 0 = 0 ∧
  ∀ i, 1 ≤ i → i < m → 1 ≤ buf.getD (1 + i * stride) 0 ∧ buf.getD (1 + i * stride) 0 ≤ m

wram_def bkCheckParBounds (pq, stride, m) {
  if m == 0 {
    return 0
  }
  if mem[pq + 1] {
    return 0
  }
  p := 0
  for i in 1 .. m {
    p := mem[pq + 1 + i * stride]
    if p == 0 {
      return 0
    }
    if m < p {
      return 0
    }
  }
  return 1
}

noncomputable def bkCheckParBoundsSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (buf, stride, m) args =>
    ⨆ pq : ℕ,
      ⌜args = [pq, stride, m] ∧ 1 + m * stride ≤ buf.length ∧ 0 < stride ∧
        buf.length + 16 < 2 ^ ws⌝ * Assn.list pq buf
  post := fun (buf, stride, m) args r =>
    ⨆ pq : ℕ,
      ⌜args = [pq, stride, m] ∧ r = if BufParBounds buf stride m then 1 else 0⌝ * Assn.list pq buf

theorem bkCheckParBounds_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hprog : prog.procs[f]? = some bkCheckParBounds) :
    Meets ws prog f ((bkCheckParBoundsSpec ws).withCost fun (_, _, m) _ => 48 * m + 44) := by
  sep_enter ⟨buf, stride, m⟩
  sep_words
  sep_step
  · have hnot : ¬ BufParBounds buf stride m := fun hb => by have := hb.1; wr_omega
    sep_run; simp [hnot]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hcond
    have h1_lt' : 1 < buf.length := by
      have : 1 * stride ≤ m * stride := Nat.mul_le_mul_right _ hm_pos; wr_omega
    have hget1 : buf[1]'h1_lt' = buf.getD 1 0 := (List.getD_eq_getElem _ _ h1_lt').symm
    sep_step
    sep_step
    · have hnot : ¬ BufParBounds buf stride m := fun hb => by
        rw [hget1] at hcond_1; exact hcond_1 hb.2.1
      sep_run
    · have hpar0 : buf.getD 1 0 = 0 := by rw [← hget1]; exact hcond_1
      sep_run
      sep_for (fun i (p0 : ℕ) =>
        ⟨[pq, stride, m, p0, i],
         1 ≤ i ∧ i ≤ m ∧ ∀ j, 1 ≤ j → j < i →
           1 ≤ buf.getD (1 + j * stride) 0 ∧ buf.getD (1 + j * stride) 0 ≤ m,
         30 * (m - i) + 4,
         [Assn.list pq buf]⟩) with p0
      · have hpi_lt : i * stride + 1 < buf.length := by
          have : (i + 1) * stride ≤ m * stride := Nat.mul_le_mul_right _ hhi
          rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
        have hbuf_end : pq + buf.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by wr_omega))
        have hget_i : buf[i * stride + 1]'hpi_lt = buf.getD (1 + i * stride) 0 := by
          rw [show 1 + i * stride = i * stride + 1 by wr_omega, List.getD_eq_getElem _ _ hpi_lt]
        sep_step
        subst hp
        sep_run
        · have hnot : ¬ BufParBounds buf stride m := fun hb => by
            have := (hb.2.2 i hlo hhi).1; rw [← hget_i] at this; wr_omega
          simp [hnot]
        · have hnot : ¬ BufParBounds buf stride m := fun hb => by
            have := (hb.2.2 i hlo hhi).2; rw [← hget_i] at this; wr_omega
          simp [hnot]
        · intro j hj1 hjlt
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjlt) with hji | rfl
          · exact hinv_2 j hj1 hji
          · rw [← hget_i]; wr_omega
      · have hok : BufParBounds buf stride m := ⟨hm_pos, hpar0, hinv_2⟩
        sep_run

/-- Pure functional model of `bkAncWalk`: walks up parent pointers for at most `rem` steps from
`cur`, setting `anc[node * m + u] := 1` at each visited node, returning `true` iff it stops at `0`. -/
def ancWalkAux (buf : List ℕ) (stride m u : ℕ) : ℕ → ℕ → List ℕ → Bool × List ℕ
  | 0, _, anc => (false, anc)
  | rem + 1, cur, anc =>
    let anc' := anc.set (cur * m + u) 1
    let p := buf.getD (1 + cur * stride) 0
    if p = 0 then (decide (cur = 0), anc')
    else ancWalkAux buf stride m u rem (p - 1) anc'

lemma ancWalkAux_length (buf : List ℕ) (stride m u rem cur : ℕ) (anc : List ℕ) :
    (ancWalkAux buf stride m u rem cur anc).2.length = anc.length := by
  induction rem generalizing cur anc with
  | zero => rfl
  | succ rem ih =>
    simp only [ancWalkAux]
    split_ifs
    · simp
    · rw [ih, List.length_set]

/-- Parent function extracted from a buffer satisfying `BufParBounds buf stride m`. -/
def bufParFn (buf : List ℕ) (stride m : ℕ) (hpb : BufParBounds buf stride m) :
    Fin m → Option (Fin m) := fun i =>
  if hp : buf.getD (1 + i.1 * stride) 0 = 0 then none
  else some ⟨buf.getD (1 + i.1 * stride) 0 - 1, by
    by_cases hi0 : i.1 = 0
    · exfalso; rw [hi0, Nat.zero_mul, Nat.add_zero] at hp; exact hp hpb.2.1
    · have := hpb.2.2 i.1 (by wr_omega) i.2; wr_omega⟩

lemma ancWalkAux_spec {buf : List ℕ} {stride m : ℕ} (hpb : BufParBounds buf stride m)
    (u : Fin m) :
    ∀ (rem : ℕ) (cur : Fin m) (anc : List ℕ), anc.length = m * m →
      let r := ancWalkAux buf stride m u.1 rem cur.1 anc
      (r.1 = true ↔ ∃ k < rem, (parentStep (bufParFn buf stride m hpb))^[k] (some cur) = some ⟨0, hpb.1⟩) ∧
      (∀ a u' : Fin m, u' ≠ u → r.2.getD (a.1 * m + u'.1) 0 = anc.getD (a.1 * m + u'.1) 0) ∧
      (∀ a : Fin m, r.2.getD (a.1 * m + u.1) 0 =
        if ∃ k < rem, (parentStep (bufParFn buf stride m hpb))^[k] (some cur) = some a
        then 1 else anc.getD (a.1 * m + u.1) 0) := by
  intro rem
  induction rem with
  | zero =>
    intro cur anc _
    simp [ancWalkAux]
  | succ rem ih =>
    intro cur anc hlen
    have hidx_lt : ∀ x y : Fin m, x.1 * m + y.1 < anc.length := by
      intro x y; rw [hlen]
      have : (x.1 + 1) * m ≤ m * m := Nat.mul_le_mul_right _ x.2
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hidx_inj : ∀ a1 u1 a2 u2 : Fin m, a1.1 * m + u1.1 = a2.1 * m + u2.1 → a1 = a2 ∧ u1 = u2 := by
      intro a1 u1 a2 u2 heq
      have hq1 : (a1.1 * m + u1.1) / m = a1.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hpb.1, Nat.div_eq_of_lt u1.2, Nat.add_zero]
      have hq2 : (a2.1 * m + u2.1) / m = a2.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hpb.1, Nat.div_eq_of_lt u2.2, Nat.add_zero]
      have hr1 : (a1.1 * m + u1.1) % m = u1.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u1.2]
      have hr2 : (a2.1 * m + u2.1) % m = u2.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u2.2]
      exact ⟨Fin.ext (by rw [← hq1, heq, hq2]), Fin.ext (by rw [← hr1, heq, hr2])⟩
    simp only [ancWalkAux]
    by_cases hp0 : buf.getD (1 + cur.1 * stride) 0 = 0
    · simp only [hp0, ↓reduceIte]
      have hpar_none : bufParFn buf stride m hpb cur = none := by
        unfold bufParFn; rw [dif_pos hp0]
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hc
          have hc0 : cur = ⟨0, hpb.1⟩ := Fin.ext (of_decide_eq_true hc)
          exact ⟨0, by wr_omega, by simp [hc0]⟩
        · rintro ⟨k, hk, hwalk⟩
          cases k with
          | zero =>
            have hc0 : cur = ⟨0, hpb.1⟩ := Option.some.inj hwalk
            simp [hc0]
          | succ k' =>
            rw [Function.iterate_succ_apply] at hwalk
            change (parentStep (bufParFn buf stride m hpb))^[k'] (bufParFn buf stride m hpb cur) = _ at hwalk
            rw [hpar_none, parentStep_iterate_none] at hwalk; cases hwalk
      · intro a u' hne
        have hne_idx : a.1 * m + u'.1 ≠ cur.1 * m + u.1 := fun h => hne (hidx_inj a u' cur u h).2
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u'),
            List.getElem_set_ne hne_idx.symm, ← List.getD_eq_getElem _ _ (hidx_lt a u')]
      · intro a
        by_cases ha : a = cur
        · subst ha
          have hex : ∃ k < rem + 1, (parentStep (bufParFn buf stride m hpb))^[k] (some a) = some a :=
            ⟨0, by wr_omega, rfl⟩
          rw [if_pos hex, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u),
              List.getElem_set_self]
        · have hno : ¬ ∃ k < rem + 1, (parentStep (bufParFn buf stride m hpb))^[k] (some cur) = some a := by
            rintro ⟨k, _, hwalk⟩
            cases k with
            | zero => exact ha (Option.some.inj hwalk).symm
            | succ k' =>
              rw [Function.iterate_succ_apply] at hwalk
              change (parentStep (bufParFn buf stride m hpb))^[k'] (bufParFn buf stride m hpb cur) = _ at hwalk
              rw [hpar_none, parentStep_iterate_none] at hwalk; cases hwalk
          have hne_idx : a.1 * m + u.1 ≠ cur.1 * m + u.1 := fun h => ha (hidx_inj a u cur u h).1
          rw [if_neg hno, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u),
              List.getElem_set_ne hne_idx.symm, ← List.getD_eq_getElem _ _ (hidx_lt a u)]
    · simp only [hp0, ↓reduceIte]
      have hcur_ne0 : cur.1 ≠ 0 := fun h => hp0 (by rw [h, Nat.zero_mul, Nat.add_zero]; exact hpb.2.1)
      have hpb_cur := hpb.2.2 cur.1 (by wr_omega) cur.2
      let nxt : Fin m := ⟨buf.getD (1 + cur.1 * stride) 0 - 1, by wr_omega⟩
      have hpar_some : bufParFn buf stride m hpb cur = some nxt := by
        unfold bufParFn; rw [dif_neg hp0]
      have hih := ih nxt (anc.set (cur.1 * m + u.1) 1) (by rw [List.length_set]; exact hlen)
      refine ⟨?_, ?_, ?_⟩
      · rw [hih.1]
        constructor
        · rintro ⟨k, hk, hwalk⟩
          refine ⟨k + 1, by wr_omega, ?_⟩
          rw [Function.iterate_succ_apply]
          change (parentStep (bufParFn buf stride m hpb))^[k] (bufParFn buf stride m hpb cur) = _
          rw [hpar_some]; exact hwalk
        · rintro ⟨k, hk, hwalk⟩
          cases k with
          | zero => exact absurd (congrArg Fin.val (Option.some.inj hwalk)) hcur_ne0
          | succ k' =>
            rw [Function.iterate_succ_apply] at hwalk
            change (parentStep (bufParFn buf stride m hpb))^[k'] (bufParFn buf stride m hpb cur) = _ at hwalk
            rw [hpar_some] at hwalk
            exact ⟨k', by wr_omega, hwalk⟩
      · intro a u' hne
        rw [hih.2.1 a u' hne]
        have hne_idx : a.1 * m + u'.1 ≠ cur.1 * m + u.1 := fun h => hne (hidx_inj a u' cur u h).2
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u'),
            List.getElem_set_ne hne_idx.symm, ← List.getD_eq_getElem _ _ (hidx_lt a u')]
      · intro a
        rw [hih.2.2 a]
        by_cases ha : a = cur
        · subst ha
          have hex : ∃ k < rem + 1, (parentStep (bufParFn buf stride m hpb))^[k] (some a) = some a :=
            ⟨0, by wr_omega, rfl⟩
          rw [if_pos hex]
          split_ifs
          · rfl
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u),
                List.getElem_set_self]
        · have hne_idx : a.1 * m + u.1 ≠ cur.1 * m + u.1 := fun h => ha (hidx_inj a u cur u h).1
          have hiff : (∃ k < rem, (parentStep (bufParFn buf stride m hpb))^[k] (some nxt) = some a) ↔
              (∃ k < rem + 1, (parentStep (bufParFn buf stride m hpb))^[k] (some cur) = some a) := by
            constructor
            · rintro ⟨k, hk, hwalk⟩
              refine ⟨k + 1, by wr_omega, ?_⟩
              rw [Function.iterate_succ_apply]
              change (parentStep (bufParFn buf stride m hpb))^[k] (bufParFn buf stride m hpb cur) = _
              rw [hpar_some]; exact hwalk
            · rintro ⟨k, hk, hwalk⟩
              cases k with
              | zero => exact absurd (Option.some.inj hwalk).symm ha
              | succ k' =>
                rw [Function.iterate_succ_apply] at hwalk
                change (parentStep (bufParFn buf stride m hpb))^[k'] (bufParFn buf stride m hpb cur) = _ at hwalk
                rw [hpar_some] at hwalk
                exact ⟨k', by wr_omega, hwalk⟩
          simp only [hiff]
          split_ifs
          · rfl
          · rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hidx_lt a u),
                List.getElem_set_ne hne_idx.symm, ← List.getD_eq_getElem _ _ (hidx_lt a u)]

/-- Single-node ancestor walk: marks all ancestors of `u` in column `u` of `panc`, returning `1`
iff the walk reaches root `0` in `< m` steps. -/
wram_def bkAncWalk (pq, stride, m, panc, u) {
  cur := u
  rem := m
  p := 0
  while rem {
    mem[panc + cur * m + u] := 1
    p := mem[pq + 1 + cur * stride]
    if p == 0 {
      if cur == 0 {
        return 1
      } else {
        return 0
      }
    }
    cur := p - 1
    rem := rem - 1
  }
  return 0
}

noncomputable def bkAncWalkSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (buf, stride, m, anc, u) args =>
    ⨆ (pq : ℕ) (panc : ℕ),
      ⌜args = [pq, stride, m, panc, u] ∧ BufParBounds buf stride m ∧
        1 + m * stride ≤ buf.length ∧ 0 < stride ∧ anc.length = m * m ∧ u < m ∧
        buf.length + m * m + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.list panc anc
  post := fun (buf, stride, m, anc, u) args r =>
    ⨆ (pq : ℕ) (panc : ℕ),
      ⌜args = [pq, stride, m, panc, u] ∧
        r = if (ancWalkAux buf stride m u m u anc).1 then 1 else 0⌝ *
        Assn.list pq buf * Assn.list panc (ancWalkAux buf stride m u m u anc).2

theorem bkAncWalk_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hprog : prog.procs[f]? = some bkAncWalk) :
    Meets ws prog f ((bkAncWalkSpec ws).withCost fun (_, _, m, _, _) _ => 48 * m + 36) := by
  sep_enter ⟨buf, stride, m, anc, u⟩
  sep_words
  have hm_pos : 0 < m := h.1
  have hbuf_end : pq + buf.length ≤ 2 ^ ws := hwords (List.ne_nil_of_length_pos (by
    have : 1 * stride ≤ m * stride := Nat.mul_le_mul_right _ hm_pos; wr_omega))
  have hanc_end : panc + anc.length ≤ 2 ^ ws := hwords_2 (List.ne_nil_of_length_pos (by
    rw [h_3]; exact Nat.mul_pos hm_pos hm_pos))
  sep_run
  sep_while (fun q : ℕ × ℕ × ℕ × List ℕ =>
      ⟨[pq, stride, m, panc, u, q.1, q.2.1, q.2.2.1],
       q.1 < m ∧ q.2.2.2.length = m * m ∧
         ancWalkAux buf stride m u q.2.1 q.1 q.2.2.2 = ancWalkAux buf stride m u m u anc,
       40 * q.2.1 + 8,
       [Assn.list pq buf, Assn.list panc q.2.2.2]⟩)
    (fun q => q.2.1) from (u, m, 0, anc) with ⟨cur, rem, p0, curAnc⟩
  · -- Loop body (`rem ≠ 0`):
    obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by wr_omega⟩
    have hcell_lt : cur * m + u < curAnc.length := by
      rw [hinv_1]
      have : (cur + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hinv
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hpar_lt : cur * stride + 1 < buf.length := by
      have : (cur + 1) * stride ≤ m * stride := Nat.mul_le_mul_right _ hinv
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hget_p : buf[cur * stride + 1]'hpar_lt = buf.getD (1 + cur * stride) 0 := by
      rw [show 1 + cur * stride = cur * stride + 1 by wr_omega, List.getD_eq_getElem _ _ hpar_lt]
    sep_step; sep_step
    subst hp
    sep_step
    · -- `p = 0`:
      have hp0' : buf.getD (1 + cur * stride) 0 = 0 := by rw [← hget_p]; exact hcond_1
      have hres : ancWalkAux buf stride m u m u anc = (decide (cur = 0), curAnc.set (cur * m + u) 1) := by
        rw [← hinv_2]
        conv_lhs => unfold ancWalkAux
        dsimp only
        rw [ite_eq_left hp0']
      rw [hres]
      sep_step
      · sep_run
      · sep_run
    · -- `p ≠ 0`:
      have hp_ne : buf.getD (1 + cur * stride) 0 ≠ 0 := by rw [← hget_p]; exact hcond_1
      have hcur_ne0 : cur ≠ 0 := fun hc0 => hp_ne (by rw [hc0, Nat.zero_mul, Nat.add_zero]; exact h.2.1)
      have hpb_cur := h.2.2 cur (by wr_omega) hinv
      have hres_step : ancWalkAux buf stride m u rem' (buf[cur * stride + 1]'hpar_lt - 1)
          (curAnc.set (cur * m + u) 1) = ancWalkAux buf stride m u m u anc := by
        rw [← hinv_2]
        conv_rhs => unfold ancWalkAux
        dsimp only
        rw [ite_eq_right hp_ne, ← hget_p]
      sep_run
  · -- Loop exit (`rem = 0`):
    have hres : ancWalkAux buf stride m u m u anc = (false, curAnc) := by
      rw [← hinv_2]; rfl
    rw [hres]
    sep_run

/-- Pure loop model for `bkAncMat`: runs `ancWalkAux` on columns `0, 1, …, k - 1`. -/
def ancMatLoop (buf : List ℕ) (stride m : ℕ) : ℕ → List ℕ → Bool × List ℕ
  | 0, anc => (true, anc)
  | k + 1, anc =>
    let r := ancMatLoop buf stride m k anc
    if r.1 then ancWalkAux buf stride m k m k r.2 else r

lemma ancMatLoop_length (buf : List ℕ) (stride m k : ℕ) (anc : List ℕ) :
    (ancMatLoop buf stride m k anc).2.length = anc.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [ancMatLoop]
    split_ifs
    · rw [ancWalkAux_length, ih]
    · exact ih

lemma ancMatLoop_spec {buf : List ℕ} {stride m : ℕ} (hpb : BufParBounds buf stride m) :
    ∀ k ≤ m,
      let r := ancMatLoop buf stride m k (List.replicate (m * m) 0)
      (r.1 = true ↔ ∀ u : Fin m, u.1 < k →
        ∃ t < m, (parentStep (bufParFn buf stride m hpb))^[t] (some u) = some ⟨0, hpb.1⟩) ∧
      (r.1 = true → ∀ a u : Fin m,
        r.2.getD (a.1 * m + u.1) 0 =
          if u.1 < k ∧ ∃ t < m, (parentStep (bufParFn buf stride m hpb))^[t] (some u) = some a
          then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [ancMatLoop], fun _ a u => ?_⟩
    simp only [ancMatLoop, Nat.not_lt_zero, false_and, ↓reduceIte]
    have hidx : a.1 * m + u.1 < (List.replicate (m * m) 0).length := by
      simp only [List.length_replicate]
      have : (a.1 + 1) * m ≤ m * m := Nat.mul_le_mul_right _ a.2
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_replicate]
  | succ k ih =>
    intro hk
    have hprev := ih (by wr_omega)
    wr_set prev := ancMatLoop buf stride m k (List.replicate (m * m) 0)
    have hprev_len : prev.2.length = m * m := by rw [ancMatLoop_length, List.length_replicate]
    by_cases hp1 : prev.1 = true
    · have hstep : ancMatLoop buf stride m (k + 1) (List.replicate (m * m) 0) =
          ancWalkAux buf stride m k m k prev.2 := by
        change (if prev.1 then ancWalkAux buf stride m k m k prev.2 else prev) = _
        rw [hp1]; rfl
      rw [hstep]
      have hwalk := ancWalkAux_spec hpb ⟨k, hk⟩ m ⟨k, hk⟩ prev.2 hprev_len
      refine ⟨?_, ?_⟩
      · rw [hwalk.1]
        constructor
        · intro hk_reach u hu
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
          · exact hprev.1.mp hp1 u hlt
          · have hu_eq : u = ⟨k, hk⟩ := Fin.ext heq
            exact hu_eq ▸ hk_reach
        · intro hall; exact hall ⟨k, hk⟩ (Nat.lt_succ_self k)
      · intro hok a u
        by_cases huk : u = ⟨k, hk⟩
        · subst huk
          rw [hwalk.2.2 a]
          have h0 : prev.2.getD (a.1 * m + k) 0 = 0 := by
            rw [hprev.2 hp1 a ⟨k, hk⟩]; simp
          rw [h0]
          simp
        · rw [hwalk.2.1 a u huk, hprev.2 hp1 a u]
          have hne : u.1 ≠ k := fun h => huk (Fin.ext h)
          have hlt_iff : u.1 < k ↔ u.1 < k + 1 := by wr_omega
          simp [hlt_iff]
    · have hstep : ancMatLoop buf stride m (k + 1) (List.replicate (m * m) 0) = prev := by
        change (if prev.1 then ancWalkAux buf stride m k m k prev.2 else prev) = _
        have hfalse : prev.1 = false := Bool.eq_false_iff.mpr hp1
        rw [hfalse]; rfl
      rw [hstep]
      refine ⟨⟨fun h => absurd h hp1, fun hall => ?_⟩, fun h => absurd h hp1⟩
      exact (hp1 (hprev.1.mpr fun u hu => hall u (by wr_omega))).elim

/-- Full ancestor-matrix predicate for buffer `buf` with width parameters `tw, W`:
`1 ≤ m ≤ bkMaxNodes W`, `BufParBounds`, and `IsRootedParent`. -/
def BufIsRooted (buf : List ℕ) (tw W : ℕ) : Prop :=
  ∃ (hm : 0 < buf.getD 0 0) (_hmM : buf.getD 0 0 ≤ bkMaxNodes W)
    (hpb : BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0)),
    IsRootedParent hm (bufParFn buf (bkNodeWords tw W) (buf.getD 0 0) hpb)

/-- Word-RAM procedure `bkAncMat`: checks `BufIsRooted buf tw W` and fills the `m × m` ancestor
matrix at `panc` (1 at `a * m + u` iff `a` is an ancestor of `u`). -/
wram_def bkAncMat (fillP : ℕ) (parBndP : ℕ) (walkP : ℕ) (pq, tw, W, panc) {
  m := mem[pq]
  maxM := 2 * (W + 1) * (W + 1) + 7 * (W + 1)
  if m == 0 {
    return 0
  }
  if maxM < m {
    return 0
  }
  stride := W + 2 * tw + 6
  ok := parBndP(pq, stride, m)
  if ok == 0 {
    return 0
  }
  _r := fillP(panc, m * m, 0)
  for u in 0 .. m {
    ok := walkP(pq, stride, m, panc, u)
    if ok == 0 {
      return 0
    }
  }
  return 1
}

noncomputable def bkAncMatSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (buf, tw, W) args =>
    ⨆ (pq : ℕ) (panc : ℕ),
      ⌜args = [pq, tw, W, panc] ∧ buf.length = bkStateWords tw W ∧
        bkStateWords tw W + bkMaxNodes W * bkMaxNodes W + 16 < 2 ^ ws⌝ *
        Assn.list pq buf * Assn.block panc (buf.getD 0 0 * buf.getD 0 0)
  post := fun (buf, tw, W) args r =>
    ⨆ (pq : ℕ) (panc : ℕ),
      ⌜args = [pq, tw, W, panc] ∧ r = if BufIsRooted buf tw W then 1 else 0⌝ *
        Assn.list pq buf *
        (if r = 1 then
           Assn.list panc (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) (buf.getD 0 0)
             (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2
         else
           Assn.block panc (buf.getD 0 0 * buf.getD 0 0))

theorem bkAncMat_meets {ws : ℕ} {prog : Program} {f fillP parBndP walkP : ℕ}
    {Tfill Tpar Twalk : ℕ → ℕ}
    (hprog : prog.procs[f]? = some (bkAncMat fillP parBndP walkP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Tfill x.1.length))
    (hpar : Meets ws prog parBndP ((bkCheckParBoundsSpec ws).withCost fun x _ => Tpar x.2.2))
    (hwalk : Meets ws prog walkP ((bkAncWalkSpec ws).withCost fun x _ => Twalk x.2.2.1)) :
    Meets ws prog f ((bkAncMatSpec ws).withCost fun (buf, _, _) _ =>
      let m := buf.getD 0 0
      Tpar m + Tfill (m * m) + m * (Twalk m + 36) + 90) := by
  sep_enter ⟨buf, tw, W⟩
  sep_words
  have hlen_pos : 0 < buf.length := by rw [h]; unfold bkStateWords; wr_omega
  have hget0 : buf[0]'hlen_pos = buf.getD 0 0 := (List.getD_eq_getElem _ _ hlen_pos).symm
  have hmaxM_eq : 2 * (W + 1) * (W + 1) + 7 * (W + 1) = bkMaxNodes W := by
    unfold bkMaxNodes; ring
  have hmaxM_lt : 2 * (W + 1) * (W + 1) + 7 * (W + 1) < 2 ^ ws := by
    rw [hmaxM_eq]
    have : bkMaxNodes W ≤ bkStateWords tw W := by
      unfold bkStateWords bkNodeWords
      have : bkMaxNodes W * 1 ≤ bkMaxNodes W * (W + 2 * tw + 6) :=
        Nat.mul_le_mul_left _ (by wr_omega)
      wr_omega
    wr_omega
  have hW1_lt : W + 1 < 2 ^ ws := by
    have : W + 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
    wr_omega
  have hstride_lt : W + 2 * tw + 6 < 2 ^ ws := by
    have hM1 : 1 ≤ bkMaxNodes W := by unfold bkMaxNodes; wr_nlinarith
    have hmul : bkNodeWords tw W ≤ bkMaxNodes W * bkNodeWords tw W :=
      Nat.le_mul_of_pos_left _ hM1
    unfold bkStateWords at h_1; unfold bkNodeWords at h_1 hmul; wr_omega
  sep_step; sep_step
  have hmaxM_w : maxM = bkMaxNodes W := by rw [hmaxM, hmaxM_eq]
  sep_step
  · have hm0 : buf.getD 0 0 = 0 := by rw [← hget0]; exact hcond
    have hnot : ¬ BufIsRooted buf tw W := fun ⟨hpos, _⟩ => by wr_omega
    sep_run
    rw [mul_comm]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
  · have hm_pos : 0 < buf.getD 0 0 := by rw [← hget0]; exact Nat.pos_of_ne_zero hcond
    sep_step
    sep_step
    · have hgt : bkMaxNodes W < buf.getD 0 0 := by rw [← hget0, ← hmaxM_w]; exact hcond_1
      have hnot : ¬ BufIsRooted buf tw W := fun ⟨_, hle, _⟩ => by wr_omega
      sep_run
      rw [mul_comm]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
    · have hmM : buf.getD 0 0 ≤ bkMaxNodes W := by rw [← hget0, ← hmaxM_w]; wr_omega
      have hfit : 1 + buf[0]'hlen_pos * (W + 2 * tw + 6) ≤ buf.length := by
        rw [hget0, h]; unfold bkStateWords bkNodeWords
        have := Nat.mul_le_mul_right (W + 2 * tw + 6) hmM; wr_omega
      have hsq_le : buf.getD 0 0 * buf.getD 0 0 ≤ bkMaxNodes W * bkMaxNodes W :=
        Nat.mul_le_mul hmM hmM
      have hsq_lt : buf[0]'hlen_pos * buf[0]'hlen_pos < 2 ^ ws := by rw [hget0]; wr_omega
      sep_step; sep_step
      subst hstride
      sep_step
      sep_step
      · rw [hok] at hcond_2
        have hnot_pb : ¬ BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) := by
          intro hpb; unfold bkNodeWords at hpb; rw [hget0] at hcond_2
          rw [ite_eq_left hpb] at hcond_2; wr_omega
        have hnot : ¬ BufIsRooted buf tw W := fun ⟨_, _, hpb, _⟩ => hnot_pb hpb
        sep_run
        rw [mul_comm]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by rw [hget0]; wr_omega))
      · rw [hok] at hcond_2
        have hpb : BufParBounds buf (bkNodeWords tw W) (buf.getD 0 0) := by
          by_contra hno; unfold bkNodeWords at hno; rw [hget0] at hcond_2
          rw [ite_eq_right hno] at hcond_2; exact hcond_2 rfl
        -- Unpack `Assn.block panc (m * m)` for `fillP`
        sep_apply (show Assn.block panc (buf.getD 0 0 * buf.getD 0 0) =
          ⨆ l : List ℕ, ⌜l.length = buf.getD 0 0 * buf.getD 0 0⌝ * Assn.list panc l from rfl)
        sep_step; sep_step
        have hrep_eq : List.replicate l.length 0 =
            (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) 0
              (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2 := by
          rw [h_2]; rfl
        sep_for (fun u (ok0 : ℕ) =>
          ⟨[pq, tw, W, panc, buf[0]'hlen_pos, maxM, W + 2 * tw + 6, ok0, 0, u],
           u ≤ buf.getD 0 0 ∧ (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u
             (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).1 = true,
           (buf.getD 0 0 - u) * (Twalk (buf.getD 0 0) + 24) + 6,
           [Assn.list pq buf,
            Assn.list panc (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u
              (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2]⟩) with ok0
        · have hhi' : u < buf.getD 0 0 := hget0 ▸ hhi
          have hcur_len : (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u
              (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2.length =
              buf.getD 0 0 * buf.getD 0 0 := by
            rw [ancMatLoop_length, List.length_replicate]
          have hstep_eq : ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) (u + 1)
              (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0) =
              ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u
                (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u
                  (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2 := by
            change (if (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u _).1 then _ else _) = _
            rw [hinv_1]; rfl
          have hmul_c : (buf.getD 0 0 - u) * (Twalk (buf.getD 0 0) + 24) =
              (Twalk (buf.getD 0 0) + 24) + (buf.getD 0 0 - (u + 1)) * (Twalk (buf.getD 0 0) + 24) := by
            conv_lhs => rw [show buf.getD 0 0 - u = 1 + (buf.getD 0 0 - (u + 1)) by wr_omega]
            rw [Nat.add_mul, Nat.one_mul]
          have hpb' : BufParBounds buf (W + 2 * tw + 6) (buf[0]'hlen_pos) := by
            rw [hget0]; exact hpb
          generalize hcurAnc : (ancMatLoop buf (bkNodeWords tw W) (buf.getD 0 0) u
            (List.replicate (buf.getD 0 0 * buf.getD 0 0) 0)).2 = curAnc at hcur_len hstep_eq ⊢
          sep_step; sep_step
          · have hwalk_eq : ancWalkAux buf (W + 2 * tw + 6) buf[0] u buf[0] u curAnc =
                ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc := by
              rw [hget0]; rfl
            rw [hok, hwalk_eq] at hcond_3
            have hfalse : (ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc).1 = false := by
              cases htv : (ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc).1
              · rfl
              · rw [htv] at hcond_3; simp at hcond_3
            have hnot_root : ¬ BufIsRooted buf tw W := by
              rintro ⟨hm', _, hpb'', hroot'⟩
              cases Subsingleton.elim hpb'' hpb
              have hwalk := (ancWalkAux_spec hpb ⟨u, hhi'⟩ (buf.getD 0 0) ⟨u, hhi'⟩ curAnc hcur_len).1
              have hreach := (isRootedParent_walk_iff hm' _).mp hroot'
              have ht := hwalk.mpr (hreach.2 ⟨u, hhi'⟩)
              rw [hfalse] at ht; cases ht
            have hite0 : (if BufIsRooted buf tw W then 1 else 0) = 0 := by simp [hnot_root]
            have hlen_w : (ancWalkAux buf (W + 2 * tw + 6) buf[0] u buf[0] u curAnc).2.length =
                buf.getD 0 0 * buf.getD 0 0 := by rw [ancWalkAux_length, hcur_len]
            generalize (ancWalkAux buf (W + 2 * tw + 6) buf[0] u buf[0] u curAnc).2 = resL at hlen_w ⊢
            sep_run
            have h1 : (1 : ℤ) ≤ (buf.getD 0 0 : ℤ) - (u : ℤ) := by wr_omega
            have h2 : (0 : ℤ) ≤ (Twalk (buf.getD 0 0) : ℤ) + 24 := by positivity
            have hmul_z : (Twalk (buf.getD 0 0) : ℤ) + 24 ≤
                ((buf.getD 0 0 : ℤ) - (u : ℤ)) * ((Twalk (buf.getD 0 0) : ℤ) + 24) := by
              simpa using Int.mul_le_mul_of_nonneg_right h1 h2
            refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by
              rw [hget0]; wr_linarith only [hmul_z])) (Assn.list_le_block hlen_w)) ?_
            rw [mul_comm]; simp only [Nat.zero_ne_one, ↓reduceIte]; exact le_rfl
          · have hwalk_eq : ancWalkAux buf (W + 2 * tw + 6) buf[0] u buf[0] u curAnc =
                ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc := by
              rw [hget0]; rfl
            rw [hok, hwalk_eq] at hcond_3
            have htrue : (ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc).1 = true := by
              cases htv : (ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc).1
              · rw [htv] at hcond_3; simp at hcond_3
              · rfl
            rw [hstep_eq]
            generalize (ancWalkAux buf (bkNodeWords tw W) (buf.getD 0 0) u (buf.getD 0 0) u curAnc) = resW at hwalk_eq htrue ⊢
            rw [hwalk_eq]
            sep_run
            have hdiff : ((buf.getD 0 0 : ℤ) - (u : ℤ)) * ((Twalk (buf.getD 0 0) : ℤ) + 24) -
                ((buf.getD 0 0 : ℤ) - ((u + 1 : ℕ) : ℤ)) * ((Twalk (buf.getD 0 0) : ℤ) + 24) =
                (Twalk (buf.getD 0 0) : ℤ) + 24 := by push_cast; ring
            rw [hget0]; wr_linarith only [hdiff]
        · -- Loop exit (`u = m`): all columns reached 0!
          have hspec := ancMatLoop_spec hpb (buf.getD 0 0) le_rfl
          have hroot : IsRootedParent hm_pos (bufParFn buf (bkNodeWords tw W) (buf.getD 0 0) hpb) := by
            rw [isRootedParent_walk_iff]
            refine ⟨?_, fun u => hspec.1.mp (hget0 ▸ hinv_1) u u.2⟩
            unfold bufParFn
            have h10 : buf.getD (1 + 0 * bkNodeWords tw W) 0 = 0 := by simpa using hpb.2.1
            rw [dite_eq_left h10]
          have hok_root : BufIsRooted buf tw W := ⟨hm_pos, hmM, hpb, hroot⟩
          sep_run
          rw [hget0, mul_comm]
          exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
        · rw [hget0, h_2]; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-! ### 4.4: Composed deterministic core module `bkCoreMod` -/

/-- Composed deterministic Word-RAM module providing the core `BKState w W` primitives
(`sliceEqual`, `bkCoversEdge`, `bkEdgesCovRow`, `bkEdgesCov`, `bkSameTrunk`, `bkCheckParBounds`,
`bkAncWalk`, `bkAncMat`), parameterized at run time by `tw, W` (linked with `WordRAM.Std.arrayMod`). -/
def bkCoreMod : Module String :=
  ⟨[
    ("sliceEqual", fun _ => sliceEqual),
    ("bkCoversEdge", fun _ => bkCoversEdge),
    ("bkEdgesCovRow", fun i => bkEdgesCovRow (i "bkCoversEdge")),
    ("bkEdgesCov", fun i => bkEdgesCov (i "bkEdgesCovRow")),
    ("bkSameTrunk", fun i => bkSameTrunk (i "sliceEqual")),
    ("bkCheckParBounds", fun _ => bkCheckParBounds),
    ("bkAncWalk", fun _ => bkAncWalk),
    ("bkAncMat", fun i => bkAncMat (i "fill") (i "bkCheckParBounds") (i "bkAncWalk"))
  ]⟩

theorem bkCoreMod_noRand : bkCoreMod.NoRand := by
  wram_no_rand

end WramBKCore

end MinorDecomp.Dyn
